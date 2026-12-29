module

public import Pairing.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square torus, including odd periods
Adapted from Kou Misaki, takkyu2/quantum-bkt-lean (QXY/{Geometry,Shell,Radial,Gauge}.lean) (Apache-2.0).
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Planar
variable {n : ℕ}

abbrev Site := Plane
abbrev Bond (n : ℕ) := Plane n × Bool
abbrev Arc (n : ℕ) := AH.Arc (Plane n) Bool
def step {n : ℕ} (i : Bool) : Plane n := if i then (0,1) else (1,0)
def tip (e : Bond n) : Plane n := e.1 + step e.2
def src (a : Arc n) : Plane n := if a.2 then tip a.1 else a.1.1
def dst (a : Arc n) : Plane n := if a.2 then a.1.1 else tip a.1
def coord (i : Bool) (x : Plane n) := if i then x.2 else x.1
def gradient (f : Plane n → ℝ) (a : Arc n) := f (dst a) - f (src a)
def energy (f : Plane n → ℝ) := ∑ a : Arc n, gradient f a ^ 2

theorem card_site (n : ℕ) : Fintype.card (Site n) = side n ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem card_bond (n : ℕ) : Fintype.card (Bond n) = 2 * side n ^ 2 := by
  rw [Fintype.card_prod, card_site, Fintype.card_bool, mul_comm]

theorem coord_add (i : Bool) (x y : Site n) :
    coord i (x + y) = coord i x + coord i y := by cases i <;> rfl

theorem coord_step (i j : Bool) :
    coord (n := n) i (step j) = if j = i then 1 else 0 := by
  cases i <;> cases j <;> rfl

theorem coord_tip (e : Bond n) (i : Bool) :
    coord i (tip e) = coord i e.1 + if e.2 = i then 1 else 0 := by
  rw [tip, coord_add, coord_step]

theorem one_ne_zero_coord : (1 : Coord n) ≠ 0 := by
  rw [Ne, ZMod.one_eq_zero_iff]
  unfold side
  omega

theorem step_ne_zero (i : Bool) : (step i : Site n) ≠ 0 := by
  intro h
  have t := coord_step (n := n) i i
  rw [h, ite_eq_left rfl] at t
  exact one_ne_zero_coord (n := n) (by cases i <;> exact t.symm)

theorem tip_ne (e : Bond n) : tip e ≠ e.1 := by
  simpa [tip] using (step_ne_zero (n := n) e.2)

theorem step_inj : Function.Injective (step (n := n)) := by
  intro i j h
  by_contra hij
  have w := congrArg (coord j) h
  rw [coord_step, coord_step, ite_eq_right hij, ite_eq_left rfl] at w
  exact one_ne_zero_coord w.symm

theorem ordered_bond {e f : Bond n} (h : e.1 = f.1) (k : tip e = tip f) : e = f := by
  rw [tip, tip, h] at k
  exact Prod.ext h (step_inj (add_left_cancel k))

theorem reverse_impossible (e f : Bond n) (h : e.1 = tip f) : tip e ≠ f.1 := by
  intro k
  have t : (step f.2 + step e.2 : Site n) = 0 := by
    rw [tip, h, tip, add_assoc] at k
    exact add_left_cancel (k.trans (add_zero _).symm)
  have u := congrArg (coord e.2) t
  rw [coord_add, coord_step, coord_step, ite_eq_left rfl] at u
  have v : coord e.2 (0 : Site n) = 0 := by cases e.2 <;> rfl
  rw [v] at u
  split at u
  · have hw := congrArg ZMod.val u
    have ho : (1 : Coord n).val = 1 := ZMod.val_one'' (by unfold side; omega)
    rw [ZMod.val_add, ho, ZMod.val_zero, Nat.mod_eq_of_lt (by unfold side; omega)] at hw
    omega
  · rw [zero_add] at u
    exact one_ne_zero_coord u

def rev (a : Arc n) : Arc n := (a.1, !a.2)

@[simp] theorem rev_rev (a : Arc n) : rev (rev a) = a := by simp [rev]
@[simp] theorem src_rev (a : Arc n) : src (rev a) = dst a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl
@[simp] theorem dst_rev (a : Arc n) : dst (rev a) = src a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl
theorem src_ne_dst (a : Arc n) : src a ≠ dst a := by
  rcases a with ⟨e, b⟩
  cases b
  · exact (tip_ne e).symm
  · exact tip_ne e

theorem val_one_coord : (1 : Coord n).val = 1 := ZMod.val_one'' (by unfold side; omega)

theorem plus_one_val (z : Coord n) :
    (z + 1).val = if z.val + 1 = side n then 0 else z.val + 1 := by
  have hz := z.val_lt
  rw [ZMod.val_add, val_one_coord]
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rad_size (z : Coord n) : 2 * rad z ≤ side n := by
  have := z.val_lt
  unfold rad
  omega

theorem rad_step (z : Coord n) :
    rad (z + 1) ≤ rad z + 1 ∧ rad z ≤ rad (z + 1) + 1 := by
  have := z.val_lt
  unfold rad
  rw [plus_one_val]
  split <;> omega

theorem R_zero : R (0 : Site n) = 0 := by simp [R, rad]
theorem R_size (x : Site n) : 2 * R x ≤ side n := by
  have h := rad_size x.1
  have k := rad_size x.2
  unfold R
  omega

theorem R_step (x : Site n) (i : Bool) :
    R (x + step i) ≤ R x + 1 ∧ R x ≤ R (x + step i) + 1 := by
  have h := rad_step x.1
  have k := rad_step x.2
  cases i <;> simp only [R, step, Bool.false_eq_true, ite_false, ite_true, Prod.fst_add,
    Prod.snd_add, add_zero] <;> omega

theorem R_arc (a : Arc n) : R (dst a) ≤ R (src a) + 1 := by
  rcases a with ⟨e, b⟩
  cases b
  · exact (R_step e.1 e.2).1
  · exact (R_step e.1 e.2).2

def band (n k : ℕ) : Finset (Coord n) := univ.filter (fun z => rad z ≤ k)

theorem band_card (n k : ℕ) : (band n k).card ≤ 2*k+1 := by
  let f : Fin (k+1) ⊕ Fin k → Coord n :=
    Sum.elim (fun i => (i.val : Coord n)) (fun i => ((side n - i.val - 1 : ℕ) : Coord n))
  have h : band n k ⊆ univ.image f := by
    intro z hz
    have h := (mem_filter.mp hz).2
    unfold rad at h
    by_cases ha : z.val ≤ k
    · exact mem_image.mpr ⟨.inl ⟨z.val, by omega⟩, mem_univ _, ZMod.natCast_zmod_val z⟩
    · have := z.val_lt
      refine mem_image.mpr ⟨.inr ⟨side n - z.val - 1, by omega⟩, mem_univ _, ?_⟩
      change ((side n - (side n - z.val - 1) - 1 : ℕ) : Coord n) = z
      rw [show side n - (side n - z.val - 1) - 1 = z.val by omega, ZMod.natCast_zmod_val]
  refine ((card_le_card h).trans card_image_le).trans ?_
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def ball (n k : ℕ) : Finset (Site n) := univ.filter (fun x => R x ≤ k)

theorem ball_card (n k : ℕ) : (ball n k).card ≤ (2*k+1)^2 := by
  have h : ball n k ⊆ band n k ×ˢ band n k := by
    intro x hx
    have hh := max_le_iff.mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh.1⟩, mem_filter.mpr ⟨mem_univ _, hh.2⟩⟩
  refine (card_le_card h).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (band_card n k) (band_card n k)

def cuts (k r s : ℕ) : Prop := (r ≤ k ∧ k < s) ∨ (s ≤ k ∧ k < r)

theorem cut_swap (k r s : ℕ) : cuts k r s ↔ cuts k s r := or_comm

theorem cut_base (k t : ℕ) (z : Coord n)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    (z.val = k ∨ z.val = side n - k - 1) ∧ t ≤ k := by
  have := z.val_lt
  unfold cuts rad at h
  rw [plus_one_val] at h
  split at h <;> omega

def rim (n k : ℕ) : Finset (Coord n) := {(k : Coord n), ((side n - k - 1 : ℕ) : Coord n)}

theorem rim_card (n k : ℕ) : (rim n k).card ≤ 2 := by
  unfold rim
  exact (card_insert_le ..).trans (by simp)

theorem rim_band (k t : ℕ) (z : Coord n)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    z ∈ rim n k ∧ t ≤ k := by
  obtain ⟨ha,hb⟩ := cut_base k t z h
  refine ⟨?_,hb⟩
  rcases ha with ha | ha
  · exact mem_insert.mpr (Or.inl (by rw [← ha, ZMod.natCast_zmod_val]))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← ha, ZMod.natCast_zmod_val])))

def boundary (n k : ℕ) : Finset (Arc n) :=
  univ.filter (fun a => cuts k (R (src a)) (R (dst a)))

def sideLabel (p : ((Coord n × Coord n) × (Bool × Bool))) : Arc n :=
  (((if p.2.1 then p.1.swap else p.1), p.2.1), p.2.2)

theorem boundary_card (n k : ℕ) : (boundary n k).card ≤ 8 * (2*k+1) := by
  let d := (rim n k ×ˢ band n k) ×ˢ (univ : Finset (Bool × Bool))
  have h : boundary n k ⊆ d.image sideLabel := by
    rintro ⟨⟨⟨x,y⟩,i⟩,b⟩ ha
    have hc : cuts k (R (x,y)) (R ((x,y) + step i)) := by
      have ht := (mem_filter.mp ha).2
      cases b
      · exact ht
      · exact (cut_swap ..).mp ht
    cases i
    · simp only [step, Bool.false_eq_true, ite_false, R, Prod.fst_add, Prod.snd_add, add_zero] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad y) x hc
      exact mem_image.mpr ⟨((x,y),(false,b)), mem_product.mpr
        ⟨mem_product.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩, mem_univ _⟩,rfl⟩
    · simp only [step, ite_true, R, Prod.fst_add, Prod.snd_add, add_zero] at hc
      rw [max_comm (rad x), max_comm (rad x)] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad x) y hc
      exact mem_image.mpr ⟨((y,x),(true,b)), mem_product.mpr
        ⟨mem_product.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩, mem_univ _⟩,rfl⟩
  refine ((card_le_card h).trans card_image_le).trans ?_
  unfold d
  rw [card_product, card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (rim_card n k) (band_card n k))).trans_eq (by ring)

theorem cosh_loss {x : ℝ} (h : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h₁ : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) h 2]
  refine (sub_le_sub_right (Real.cosh_le_exp_half_sq x) 1).trans ?_
  have e := (le_abs_self _).trans (Real.abs_exp_sub_one_le h₁)
  rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at e
  linarith

def harmonicSum (d : ℕ) := ∑ k ∈ range d, (2 * (k : ℝ) + 1)⁻¹

theorem harmonic_nonneg (d : ℕ) : 0 ≤ harmonicSum d :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_succ (d : ℕ) : harmonicSum (d+1) =
    harmonicSum d + (2 * (d : ℝ) + 1)⁻¹ := sum_range_succ ..

theorem harmonic_log (d : ℕ) : Real.log (1 + (d : ℝ)) ≤ 2 * harmonicSum d := by
  induction d with
  | zero => simp [harmonicSum]
  | succ d ih =>
    rw [harmonic_succ, Nat.cast_succ, mul_add]
    have he := Real.log_le_sub_one_of_pos (show 0 < (1 + ((d : ℝ) + 1)) / (1 + d) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    have h : (1 + ((d : ℝ) + 1)) / (1 + d) - 1 ≤ 2 * (2 * (d : ℝ) + 1)⁻¹ := by
      field_simp
      linarith
    linarith

def shellField (d : ℕ) (t : ℝ) (x : Site n) := t * harmonicSum (min d (R x))

theorem shell_height (t : ℝ) (x : Site n) :
    shellField (R x) t x - shellField (R x) t (0 : Site n) = t * harmonicSum (R x) := by
  simp [shellField, R_zero, harmonicSum]

theorem shell_step (d r : ℕ) (t : ℝ) :
    t * harmonicSum (min d (r+1)) - t * harmonicSum (min d r) =
      if r < d then t * (2 * (r : ℝ) + 1)⁻¹ else 0 := by
  split
  · next h => rw [min_eq_right h, min_eq_right h.le, harmonic_succ]; ring
  · next h => rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

theorem raw_step {d r s : ℕ} (t : ℝ) (h : r ≤ s) (h' : s ≤ r + 1) :
    (t * harmonicSum (min d s) - t * harmonicSum (min d r)) ^ 2 =
      ∑ k ∈ range d, if cuts k r s then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  rcases h.eq_or_lt with e|e
  · subst s
    have he (k : ℕ) : ¬ cuts k r r := by unfold cuts; omega
    simp [he]
  have he : s = r + 1 := by omega
  subst s
  have hc (k : ℕ) : cuts k r (r+1) ↔ k = r := by unfold cuts; omega
  simp only [shell_step, hc, sum_ite_eq', mem_range]
  split <;> simp

theorem shell_sq (d : ℕ) (t : ℝ) (a : Arc n) :
    gradient (shellField d t) a ^ 2 = ∑ k ∈ range d,
      if a ∈ boundary n k then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  simp only [boundary, mem_filter, mem_univ, true_and, gradient, shellField]
  rcases le_total (R (src a)) (R (dst a)) with h|h
  · exact raw_step t h (R_arc a)
  · rw [sub_sq_comm]
    have e : R (src a) ≤ R (dst a) + 1 := by simpa using R_arc (rev a)
    simp_rw [cut_swap _ (R (src a)) (R (dst a))]
    exact raw_step t h e

theorem raw_bound {d r s : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : r ≤ s)
    (h' : s ≤ r + 1) :
    |t * harmonicSum (min d s) - t * harmonicSum (min d r)| ≤ 1 := by
  rcases h.eq_or_lt with e|e
  · rw [e, sub_self, abs_zero]; exact zero_le_one
  rw [show s = r + 1 by omega, shell_step]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right ht (inv_le_one_of_one_le₀ (by simp))).trans ht'
  · simp

theorem shell_bound (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : Arc n) :
    |gradient (shellField d t) a| ≤ 1 := by
  unfold gradient shellField
  rcases le_total (R (src a)) (R (dst a)) with h|h
  · exact raw_bound ht ht' h (R_arc a)
  · rw [abs_sub_comm]
    exact raw_bound ht ht' h (by simpa using R_arc (rev a))

theorem shell_energy (n d : ℕ) (t : ℝ) :
    energy (n := n) (shellField d t) ≤ 8 * t ^ 2 * harmonicSum d := by
  simp only [energy, shell_sq, harmonicSum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hc : ((boundary n k).card : ℝ) ≤ 8 * (2 * k + 1 : ℝ) := by
    exact_mod_cast boundary_card n k
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq ?_
  field_simp

end AH.Planar
