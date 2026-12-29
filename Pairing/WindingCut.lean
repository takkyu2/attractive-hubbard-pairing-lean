module

public import Pairing.BandDistance
public import Pairing.BondJets
public import Pairing.Seams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The oriented displacement is an exact gradient away from an antipodal cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Panel GibbsTrace

variable {X I : Type} [AddCommGroup X] {δ : I → X} {l : ℕ}
def flow (δ : I → X) (i : I) (x y : X) : ℝ :=
  if h : ∃ e, src δ e = x ∧ dst δ e = y then Strong.direction i h.choose else 0

theorem flow_bound (i : I) (x y : X) : |flow δ i x y| ≤ 1 := by
  unfold flow Strong.direction
  split_ifs <;> norm_num

theorem flow_self (hd : Simple δ) (i : I) (x : X) : flow δ i x x = 0 := by
  refine dite_eq_right ?_
  rintro ⟨e,he,he'⟩
  exact Strong.arc_distinct hd e (he'.trans he.symm)

theorem flow_arc (hd : Simple δ) (i : I) (e : Arc X I) :
    flow δ i (src δ e) (dst δ e) = Strong.direction i e := by
  have he : ∃ k, src δ k = src δ e ∧ dst δ k = dst δ e := ⟨e,rfl,rfl⟩
  rw [flow,dite_eq_left he,Strong.arc_unique hd he.choose_spec.2 he.choose_spec.1]

variable [Fintype I] (g : Spectral.Grid δ (side l)) (i : I) (z : X)

def far := ramp g i (height g i z + antipode l)

omit [Fintype I] in
theorem far_bound (x : X) : |far g i z x| ≤ (side l:ℝ) := by
  rw [far,ramp,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (ZMod.val_lt _).le

theorem far_edge (hd : Simple δ) (e : Arc X I) (he : separation g z e.1.1 < side l/2) :
    flow δ i (src δ e) (dst δ e) = far g i z (src δ e) - far g i z (dst δ e) := by
  rw [flow_arc hd]
  rcases e with ⟨⟨x,j⟩,b⟩
  change separation g z x < side l/2 at he
  have hn : height g i x ≠ height g i z + antipode l := by
    intro hx
    have hh : height g i (x-z) = antipode l := by
      rw [height,map_sub,Pi.sub_apply]
      change height g i x - height g i z = _
      rw [hx,add_sub_cancel_left]
    have ht := single_le_sum (f := fun a => rad (height g a (x-z)))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hh,rad,antipode_val] at ht
    unfold separation at he
    omega
  have hh := seam_axial g i (height g i z + antipode l)
  by_cases hj : j = i
  · subst j
    have hx := hh.1 x
    simp only [Pi.sub_apply,Pi.one_apply,seam,ite_eq_right hn,sub_zero] at hx
    cases b <;> simp [Strong.direction,src,dst,far] <;> linarith only [hx]
  cases b <;> simp [Strong.direction,src,dst,far,hj,hh.2 x j hj]

theorem far_exact (hd : Simple δ) {x y : X} (hn : neighbors δ x y)
    (hx : separation g z x + 1 < side l/2) :
    flow δ i x y = far g i z x - far g i z y := by
  rcases hn with rfl|⟨e,hh⟩
  · rw [flow_self hd,sub_self]
  have aux (a : Arc X I) (hx' : separation g z (src δ a) + 1 < side l/2) :
      flow δ i (src δ a) (dst δ a) = far g i z (src δ a) - far g i z (dst δ a) := by
    apply far_edge g i z hd
    rcases a with ⟨⟨w,j⟩,_|_⟩
    · exact Nat.lt_of_succ_lt hx'
    exact (separation_step g z w j).2.trans_lt hx'
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases e with
    | inl a => exact aux a hx
    | inr w => exact (flow_self hd i w).trans (sub_self _).symm
  cases e with
  | inl a =>
    change flow δ i (dst δ a) (src δ a) = _
    have h := aux (rev a)
    rw [src_rev,dst_rev] at h
    exact h hx
  | inr w => exact (flow_self hd i w).trans (sub_self _).symm

def pivot (x h : X) := far g i z h + flow δ i x h

omit [Fintype I] in
theorem pivot_bound (x h : X) : |pivot g i z x h| ≤ (side l:ℝ) + 1 :=
  (abs_add_le ..).trans (add_le_add (far_bound ..) (flow_bound ..))

def saving (l : ℕ) := (2:ℝ)^(side l / 2 - 2)

theorem pivot_error (hd : Simple δ) {x y h k : X} (hx : neighbors δ x h)
    (hy : neighbors δ y k) (he : neighbors δ x y) :
    |flow δ i x y - (pivot g i z x h - pivot g i z y k)| * saving l ≤
      (2:ℝ)^separation g z x * (7 * (side l:ℝ)) := by
  by_cases hu : separation g z x + 2 < side l/2
  · have hv := space_lip g z y x he.flip
    rw [pivot,pivot,far_exact g i z hd hx (by omega),far_exact g i z hd hy (by omega),
      far_exact g i z hd he (by omega),add_sub_cancel,add_sub_cancel,sub_self,abs_zero,zero_mul]
    positivity
  rw [mul_comm]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega :
    side l / 2 - 2 ≤ separation g z x)) ?_ (abs_nonneg _) (by positivity)
  refine (abs_sub ..).trans ((add_le_add (flow_bound ..)
    ((abs_sub ..).trans (add_le_add (pivot_bound ..) (pivot_bound ..)))).trans ?_)
  have h1 : 1 ≤ (side l:ℝ) := by exact_mod_cast (by unfold side; omega : 1 ≤ side l)
  linarith

omit [Fintype I] in
theorem pivot_home (hd : Simple δ) (x : X) : pivot g i z x x = far g i z x := by
  rw [pivot,flow_self hd,add_zero]

theorem cut_error (hd : Simple δ) {x y : X} (he : neighbors δ x y) :
    |flow δ i x y - (far g i z x - far g i z y)| * saving l ≤
      (2:ℝ)^separation g z x * (7 * (side l:ℝ)) := by
  simpa only [pivot_home g i z hd] using pivot_error g i z hd (.inl rfl) (.inl rfl) he

end AH.Sweep.Beacon
