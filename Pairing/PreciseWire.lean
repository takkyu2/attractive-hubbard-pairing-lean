module

public import Pairing.ManyBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Retain the full mismatch cost except for the horizontal steps. -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wire.Many
open GibbsTrace Records

variable {n : ℕ} {X I W : Type} [Fintype I] [AddCommGroup X]
  (r : Rays n X W) (δ : I → X) {a b c R : ℝ} {p : Node n X → ℝ}

local notation "L" => net r δ

private theorem reserve (hc : 0 ≤ c) (hu : c ≤ 1) :
    Real.exp (-c) ≤ 1 - c/2 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) (by linarith : 0 ≤ 1-c/2)
  nlinarith only [h,hc,hu]

variable (hc : 0 ≤ c) (hu : c ≤ 1) (hp : Smooth δ p (2*(a-c)) R)
include hc hu hp

theorem upward (z : Node n X) (s : Bool) :
    tilt L (cost a b) p (leave z s) * factor (leave (I := I) (W := W) z s) ≤ 1 - c/2 := by
  rcases z with ⟨t,x⟩
  suffices he : p (dst r δ (leave (t,x) s)) - p (t,x) ≤ a-c by
    change (Real.exp (-a) * Real.exp (p (dst r δ (leave (t,x) s)) -
      p (src r (leave (I := I) (t,x) s))))*1 ≤ _
    rw [mul_one,src_leave,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [he])).trans (reserve hc hu)
  cases s
  · change p (t+1,x) - p (t,x) ≤ _
    linarith only [(abs_le.mp (hp.clock t x)).2]
  have he := (abs_le.mp (hp.clock (t-1) x)).1
  rw [sub_add_cancel] at he
  change p (t-1,x) - p (t,x) ≤ _
  linarith only [he]

theorem precise (hR : 0 < R) (hb : 0 ≤ b) (hw : 64*Fintype.card I*b*R ≤ c) (i : Edge n X I W) :
    (∑ j ∈ (L).next i, tilt L (cost a b) p j * factor j) ≤ factor i := by
  change (∑ j ∈ choices r δ i, tilt L (cost a b) p j * factor j) ≤ factor i
  let z := dst r δ i
  rcases i with ⟨y,s⟩|i
  · change (∑ j ∈ insert (leave z s) (fanout z), tilt L (cost a b) p j * factor j) ≤ 1
    rw [sum_insert (leave_not z s)]
    have h := horizontal_price (b := b) r δ hR hb hp z
    simp only [fanout,sum_image (side_inj z).injOn,tilt,cost] at h ⊢
    have hv := upward (b := b) r δ hc hu hp z s
    simp only [tilt,cost] at hv
    linarith only [h,hv,hw]
  change (∑ j ∈ {leave z false,leave z true}, tilt L (cost a b) p j * factor j) ≤ 2
  rw [sum_insert (by simp [leave]),sum_singleton]
  linarith only [upward (b := b) r δ hc hu hp z false,
    upward (b := b) r δ hc hu hp z true,hc]

omit hc hu hp
variable [Fintype X] (t U μ β : ℝ)

theorem prices :
    ∀ᶠ N : ℕ in atTop, ∀ M : Sites X, ∀ s : Bool, ∀ m : ℕ, N = m+m →
    Priced m (2*Z δ t U μ β) (verticalPrice (dt N * β * U/2) M)
      (protectedStep δ t U μ β M s (dt N)) := by
  rw [Filter.eventually_all]
  intro M
  rw [Filter.eventually_all]
  intro s
  have hz := Z_pos δ t U μ β
  have he := keep_limit (guard_sq M s) (show prepaid δ t U μ β M 0 = 1 from rectified_zero ..)
    (prepaid_deriv δ t U μ β M)
  have hb : Real.exp (-(β*U/2 * M.card)) * subZ (H δ t U μ) (guard M s) β <
      Real.exp (-(β*U/2)*M.card) * (2*Z δ t U μ β) := by
    rw [neg_mul]
    exact mul_lt_mul_of_pos_left
      ((show subZ (H δ t U μ) (guard M s) β ≤ Z δ t U μ β from
        subZ_le (guard_sq M s) (H_symm ..) (guard_symm M s) β).trans_lt
        (by linarith only [hz])) (Real.exp_pos _)
  filter_upwards [he.eventually (gt_mem_nhds hb),eventually_gt_atTop (0:ℕ)]
    with N hN hn m em
  apply priced_symm _ (p := verticalPrice (dt N * β * U/2) M)
    (compression_symm (prepaid_symm ..) (guard_symm M s)) (Real.exp_pos _)
  rw [← em,show dt N * β * U / 2 = dt N * β * (2*U)/4 by ring,
    vertical_power M N hn,show β*(2*U)/4 = β*U/2 by ring]
  exact hN.le

end AH.Wire.Many
