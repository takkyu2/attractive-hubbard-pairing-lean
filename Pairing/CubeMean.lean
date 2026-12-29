module

public import Pairing.CubeParams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From subset costs before normalizing to the transferred weight -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

variable [Fintype I] {K : ℕ} {Z₀ : Ω → Finset I} {W₀ : Ω → Finset E}
  {c₁ c₂ : ℝ}

variable {α H₀ B₀ : ℝ} {k : ℕ} {H : Mass Ω} {Λ : Type} {π : Mean Λ}
  {T : Λ → Map n u v a b}

def bill (H : Mass Ω) (K d : ℕ) (q B₀ : ℝ)
    (cost : I → ℕ) (Z₀ : Ω → Finset I) (W₀ : Ω → Finset E) :=
  H.buys Z₀ B₀ (outsidePrice K (q^2) cost) ∧
  H.buys W₀ B₀ (insidePrice d (q^2))

theorem bill.accept (h : bill H K d q (2*H.total) cost Z₀ W₀)
    (hset : Settings α d q δ ε k) (hs : Labels loc cost K) (hu : degree u d) (hm : Slope M) :
    H.total/2 ≤ H.sum (fun o => bit ((fill M loc cost (Z₀ o)).ok (W₀ o))) := by
  rcases le_or_gt H.total 0 with hz|hz
  · rw [H.zero hz]; linarith
  have hp : 0 ≤ 2*H.total := by positivity
  have hh := sparse_accept hs hu hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hset.rare hset.bound (h.1.grants hz hp) (h.2.grants hz hp) (hset.reject.trans (by norm_num))
  rw [← sq,Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ hz.ne'] at hh
  have he : 1/2 ≤ 1-4*((2:ℝ))*(growth*(2*q)) := by linarith [hset.reject]
  rw [← H.full hz]
  exact (show H.total/2 = H.total*(1/2) by ring).le.trans
    (mul_le_mul_of_nonneg_left (he.trans hh) hz.le)

theorem bill.collision (h : bill H K d q H₀ cost Z₀ W₀)
    (hset : Settings α d q δ ε k) (hs : Labels loc cost K) (hu : degree u d)
    (hm : Slope M) (hl : Slope L) (hb : 0 ≤ H₀) :
    H.sum (fun o => Route.collision (fill M loc cost (Z₀ o)) (fill L loc cost (Z₀ o)) δ (W₀ o)) ≤
      H₀ * Real.exp (α * closeSum (projected M) (projected L)) := by
  rcases le_or_gt H.total 0 with hz|hz
  · rw [H.zero hz]; positivity
  have hh := sparse_cost hs hu hm hl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hset.rare hset.bound (h.1.grants hz hb) (h.2.grants hz hb) hset.window.margin.le
    hset.gain hset.small hset.spend
  rw [← sq,Real.sq_sqrt (by positivity)] at hh
  rw [← H.full hz]
  apply (mul_le_mul_of_nonneg_left hh hz.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ hz.ne']
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    hset.budget (sum_nonneg (fun _ _ => nearby_nn ..)))) hb

end AH.Cubic
