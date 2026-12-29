module

public import Pairing.CutSchedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concurrent physical cut prices before removal of the clock mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]

variable {θ : ℝ}


variable {I : Type} [Fintype I] [AddCommGroup X] {δ : I → X} {t U μ β : ℝ} (i : I)
  {l w L : ℕ} {C : Fin m → Single X} {c : Cuts X m l}

theorem cuts_nn (δ : I → X) (t μ : ℝ) (hU : 0 ≤ U) (hβ : 0 ≤ β) :
    ∀ᶠ n in atTop, ∀ (d : Cuts X n k), 0 ≤ cutMass δ t U μ β i d := by
  filter_upwards [Records.mass_nonneg X hU hβ] with n hn d
  exact sum_nonneg fun T _ => mul_nonneg (hn T) (sq_nonneg _)

theorem joint_limit (δ : I → X) (t U μ β : ℝ) (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hc : c.holds C) (p : Fin k → X → ℝ) :
    Tendsto (fun n => ∑ x, ∑ y, Supply.law p x * Supply.law p y *
      cutMass δ t U μ β i (aligned θ n x c y)) atTop
      (𝓝 (Z δ t U μ β * ∑ x, ∑ y, Supply.law p x * Supply.law p y *
        Supply.marked δ t U μ β (2*θ*β) (ordered C) x y)) := by
  have he := tendsto_finsetSum (s := univ) fun x _ =>
    tendsto_finsetSum (s := univ) fun y _ =>
      (cut_limit δ t U μ β i h hc x y).const_mul (Supply.law p x * Supply.law p y)
  simp only [mul_left_comm _ (Z δ t U μ β),← Finset.mul_sum] at he
  exact he

open Spectral
variable {ρ D r ε : ℝ} {g : Grid δ L} {p : Fin k → X → ℝ}

theorem joint_price (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hc : c.holds C) (hb : Bound (ordered C) 1)
    (hU : 0 ≤ U) (hβ : 0 ≤ β) (hl : Supply.Estimate g w ρ t U μ β)
    (hD : 0 ≤ D) (hr : 0 < r) (he : 10^11*D*ρ ≤ r)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (h₁ : ∀ z, 2^Fintype.card I * (2*D*Supply.reach p z) ≤ r)
    (h₂ : ∀ z x, Swarm.Covers g w z x → Supply.reach p x ≤ D*Supply.reach p z)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (B : ℝ) (F : (Fin k → X) → (Fin k → X) → ℝ),
      0 ≤ B → (∀ x y, F x y ≤ B * Supply.law p x * Supply.law p y) →
      ∑ x, ∑ y, F x y * cutMass δ t U μ β i (aligned θ n x c y) ≤
        B * (Z δ t U μ β * (2*r^k) + ε) := by
  have ht := joint_limit i δ t U μ β h hc p
  have hu : 2*θ*β ∈ Set.Icc 0 (β/2) :=
    ⟨mul_nonneg (mul_nonneg (by norm_num) h.1) hβ,by
      linarith only [mul_le_mul_of_nonneg_right h.2 hβ]⟩
  have hv := hl k _ D r p _ (fun x y => Supply.law p x * Supply.law p y) 1 hu hD hr
    he hp hm h₁ h₂ hb zero_le_one (fun x y => by rw [one_mul])
  rw [one_mul] at hv
  have hz := (mul_le_mul_of_nonneg_left hv (Z_pos δ t U μ β).le).trans_lt
    (lt_add_of_pos_right _ hε)
  filter_upwards [eventually_ge_atTop (4*k+2*m),cuts_nn (k := k+l) i δ t μ hU hβ,
    ht.eventually (gt_mem_nhds hz)] with n hn h₀ hh B F hB hF
  rw [← split_time k m h hn] at h₀
  apply le_trans _ (mul_le_mul_of_nonneg_left hh.le hB)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hF x y) (h₀ _)

end AH.Sweep
