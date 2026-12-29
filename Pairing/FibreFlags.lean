module

public import Pairing.FibreWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint cost of determinant reads after both reweightings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

variable (r : M.Perm)
local notation "ℓ" => (line r (shut M.I))
local notation "Ω₀" => (raw M.K (shut M.I) r)

theorem ticket (S : Finset (M.I × M.I)) :
    M.toll r (fun _ z => ∀ e ∈ S, z e = true) ≤ M.norm r * ∏ e ∈ S, 2*M.a e := by
  rw [toll,event,norm,actual]
  by_cases hp : Ω₀ = 0
  · simp only [hp,zero_mul,le_refl]
  rw [← look ℓ M.dice,mean,mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (M.raw_nn ..)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (M.price_nn _)
  simpa only [reading,bit,mul_ite,mul_one,mul_zero] using
    M.g.reads ℓ t M.ord M.near (M.bound r _ (.inl rfl) hp) S

end Deck
end AH.Fibre
