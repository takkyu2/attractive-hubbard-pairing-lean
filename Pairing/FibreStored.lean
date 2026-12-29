module

public import Pairing.FibreSnap

/-! # Integration over all masked records with both endpoint bijections and defects -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

variable (H : I → Prop) (W : (I → Pick Y) → ℝ)
    (r : I ≃ Y) (w : I → Option Bool) (F : (I → Option (Pick Y)) → ℝ)

theorem locked_sum (hp : raw K w r ≠ 0 → 0 ≤ W (line r w))
    (hl : ∀ l l', (∀ i, H i → l i = l' i) → W l = W l') :
    ∑ k, store H W k * (raw (locked H k K) w r * F k) =
      W (line r w) * (raw K w r * F (snap H (line r w))) := by
  simp only [raw_locked,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  by_cases h : raw K w r = 0
  · simp only [h,zero_mul,mul_zero]
  rw [stored H W _ (hp h) (fun l => hl l _)]

end AH.Fibre
