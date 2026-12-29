module

public import Pairing.SquaredPrice

/-! # Summing over fixed geometric descriptions of simultaneous trajectory erasures -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore


variable {X I Ω κ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype Ω] [Fintype κ]
  {N : ℕ} {δ : I → X} {t U μ β : ℝ} {i : I} {B : ℝ}
  {f h : κ → Point X I N}

def switch (W : Point X I N → Prop) : Equiv.Perm (Record X N) where
  toFun := toggle W
  invFun := toggle W
  left_inv := toggle_twice W
  right_inv := toggle_twice W

theorem reindex_price
    (W : Ω → Point X I N → Prop)
    (pay earned : Ω → Record X N → ℝ)
    (hm : ∀ T : Record X N, 0 ≤ Records.mass U β T)
    (hs : ∀ o T, earned o T * original δ t U μ β i T ≤
      pay o (toggle (W o) T) * forced δ t U μ β i f h (toggle (W o) T))
    (hc : ∀ T, ∑ o, pay o T ≤ B) :
    ∑ T, (∑ o, earned o T) * original δ t U μ β i T ≤
      B * ∑ T, forced δ t U μ β i f h T := by
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ o, ∑ T, pay o T * forced δ t U μ β i f h T := by
      refine sum_le_sum fun o _ => ?_
      rw [← Equiv.sum_comp (switch (W o)) (fun T => pay o T * forced δ t U μ β i f h T)]
      exact sum_le_sum fun T _ => hs o T
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      simp only [← sum_mul]
      exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hc T) (forced_nn (hm T))

theorem event_price
    (W : Ω → Point X I N → Prop) (good : Ω → Record X N → Prop)
    (pay : Ω → Record X N → ℝ)
    (hm : ∀ T : Record X N, 0 ≤ Records.mass U β T)
    (hp : ∀ o T, 0 ≤ pay o T)
    (hs : ∀ o T, good o T → original δ t U μ β i T ≤
      pay o (toggle (W o) T) * forced δ t U μ β i f h (toggle (W o) T))
    (hc : ∀ T, ∑ o, pay o T ≤ B) :
    ∑ T, ((univ.filter fun o => good o T).card:ℝ) * original δ t U μ β i T ≤
      B * ∑ T, forced δ t U μ β i f h T := by
  have he (T) : ((univ.filter fun o => good o T).card:ℝ) =
      ∑ o, if good o T then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [he]
  apply reindex_price W pay _ hm _ hc
  intro o T
  split
  · rename_i hg
    rw [one_mul]
    exact hs o T hg
  rw [zero_mul]
  exact mul_nonneg (hp _ _) (forced_nn (hm _))

end AH.Sweep.Panel
