module

public import Pairing.Characters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Lower dispersion estimates and a count of frequencies -/

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Real
namespace AH.Spectral

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def dist (x : ZMod n) := min x.val (n-x.val)
def width (k : Torus I n) := univ.sup fun i => dist (k i)

theorem dist_lt (x : ZMod n) : dist x < n :=
  lt_of_le_of_lt (min_le_left ..) x.val_lt

theorem width_lt (k : Torus I n) : width k < n := by
  by_cases h : Nonempty I
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => dist (k i))
    rw [width,hi]
    exact dist_lt _
  have : IsEmpty I := not_nonempty_iff.mp h
  simp [width,NeZero.pos n]

theorem dist_zero {x : ZMod n} (h : dist x = 0) : x = 0 := by
  have he := x.val_lt
  apply ZMod.val_injective n
  rw [ZMod.val_zero]
  unfold dist at h
  omega

theorem width_zero {k : Torus I n} (h : width k = 0) : k = 0 := by
  funext i
  exact dist_zero (Nat.eq_zero_of_le_zero ((le_sup (f := fun j => dist (k j)) (mem_univ i)).trans h.le))

theorem low_frequency (x : ZMod n) (h : x.val * 2 ≤ n) :
    4 * (x.val : ℝ) / n ≤ ‖ZMod.stdAddChar x - 1‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hx : (x.val:ℝ)*2 ≤ n := by exact_mod_cast h
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  let v := 2 * π * (x.val / (n:ℝ)) / 2
  have hv : v ≤ π/2 := by
    unfold v
    field_simp
    linarith
  have e := Real.mul_le_sin (show 0 ≤ v by unfold v; positivity) hv
  calc
    _ = 2 * (2 / π * v) := by unfold v; field_simp; ring
    _ ≤ 2 * Real.sin v := by gcongr
    _ ≤ _ := le_abs_self _

theorem frequency (x : ZMod n) :
    4 * (dist x : ℝ) / n ≤ ‖ZMod.stdAddChar x - 1‖ := by
  by_cases h : x.val * 2 ≤ n
  · rw [dist,min_eq_left (by omega)]
    exact low_frequency x h
  have : NeZero x := ⟨by intro e; simp [e] at h⟩
  have hz : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  have he : ‖ZMod.stdAddChar (-x) - 1‖ = ‖ZMod.stdAddChar x - 1‖ := by
    rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj hz,← map_one (starRingEnd ℂ),← map_sub,
      RCLike.norm_conj,map_one]
  rw [← he,dist,min_eq_right (by omega),← ZMod.val_neg_of_ne_zero x]
  exact low_frequency _ (by rw [ZMod.val_neg_of_ne_zero]; omega)

theorem minimal [Nonempty I] (k : Torus I n) :
    (4 * (width k : ℝ) / n)^2 ≤ dispersion k := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => dist (k i))
  rw [width,hi]
  refine (pow_le_pow_left₀ (by positivity) (frequency (k i)) 2).trans ?_
  exact single_le_sum (f := fun j => ‖ZMod.stdAddChar (k j) - 1‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

def strand (n r : ℕ) [NeZero n] : Finset (ZMod n) := {(r : ZMod n), ((n-r:ℕ) : ZMod n)}
def strip (n r : ℕ) [NeZero n] := (range (r+1)).biUnion (fun s => strand n s)
def sideSet (n r : ℕ) [NeZero n] (i : I) :=
  Fintype.piFinset fun j : I => if j = i then strand n r else strip n r

theorem strand_mem (x : ZMod n) : x ∈ strand n (dist x) := by
  have hv := x.val_lt
  rw [strand,dist,mem_insert,mem_singleton]
  rcases le_total x.val (n-x.val) with h|h
  · left; rw [min_eq_left h,ZMod.natCast_zmod_val]
  right; rw [min_eq_right h,Nat.sub_sub_self hv.le,ZMod.natCast_zmod_val]

theorem strip_mem {x : ZMod n} {r : ℕ} (h : dist x ≤ r) : x ∈ strip n r :=
  mem_biUnion.mpr ⟨dist x,mem_range.mpr (by omega),strand_mem x⟩

theorem strand_card (n r : ℕ) [NeZero n] : (strand n r).card ≤ 2 := by
  unfold strand
  exact (card_insert_le ..).trans (by simp)

theorem strip_card (n : ℕ) [NeZero n] {r : ℕ} (hr : 0 < r) : (strip n r).card ≤ 4*r := by
  apply card_biUnion_le.trans
  apply (sum_le_sum fun i _ => strand_card n i).trans
  simp only [sum_const,card_range,smul_eq_mul]
  omega

theorem side_count (n : ℕ) [NeZero n] {r : ℕ} (hr : 0 < r) (i : I) :
    (sideSet n r i).card ≤ 2 * (4*r)^(Fintype.card I-1) := by
  rw [sideSet,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i)]
  simp only [↓reduceIte]
  apply Nat.mul_le_mul (strand_card ..)
  calc
    _ ≤ ∏ _j ∈ univ.erase i, 4*r := by
      apply Finset.prod_le_prod
      intro j hj
      rw [ite_eq_right (mem_erase.mp hj).1]
      exact strip_card _ hr
    _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ _),card_univ]

theorem layer_count (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Nonempty I]
    {r : ℕ} (hr : 0 < r) :
    (univ.filter (fun k : Torus I n => width k = r)).card ≤
      Fintype.card I * (2 * (4*r)^(Fintype.card I - 1)) := by
  have he : (univ.filter (fun k : Torus I n => width k = r)) ⊆
      univ.biUnion (fun i : I => sideSet n r i) := by
    intro k hk
    have hw := (mem_filter.mp hk).2
    obtain ⟨i,hi,h⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => dist (k i))
    refine mem_biUnion.mpr ⟨i,hi,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    split
    · rename_i e; subst j
      rw [← hw, width,h]
      exact strand_mem _
    apply strip_mem
    rw [← hw]
    exact le_sup (f := fun j => dist (k j)) (mem_univ j)
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => side_count n hr i).trans_eq (by simp)

end AH.Spectral
