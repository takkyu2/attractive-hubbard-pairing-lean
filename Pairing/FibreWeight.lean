module

public import Pairing.FibreActual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive weights of table events at a specified endpoint matching -/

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

def norm := M.actual r (shut _) (fun _ => 1)
def toll (A : M.Table → M.Flags → Prop) :=
  M.event r (shut _) (fun t z => bit (A t z))

theorem all : M.event r (shut _) (fun _ _ => 1) = M.norm r :=
  M.tracks_eq r (.inl rfl) (fun _ => 1)

theorem inc {F F' : M.Table → M.Flags → ℝ} (h : ∀ t z, F t z ≤ F' t z) :
    M.event r (shut _) F ≤ M.event r (shut _) F' := by
  by_cases hp : Ω₀ = 0
  · simp only [event,hp,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (h t z) ?_) (M.price_nn t)) (M.raw_nn ..)
  exact M.g.piece_nn _ _ _ _ _ _ (M.bound r _ (.inl rfl) hp) _

theorem events_sum {D : Type} (S : Finset D) (F : D → M.Table → M.Flags → ℝ) :
    M.event r (shut _) (fun t z => ∑ b ∈ S, F b t z) =
      ∑ b ∈ S, M.event r (shut _) (F b) := by
  simp only [event,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem norm_nn : 0 ≤ M.norm r := by
  have he := M.inc r (F := fun _ _ => 0) (F' := fun _ _ => 1) (fun _ _ => zero_le_one)
  rw [M.all] at he
  simpa only [event,mul_zero,sum_const_zero] using he

theorem sub {A B : M.Table → M.Flags → Prop} (h : ∀ t z, A t z → B t z) :
    M.toll r A ≤ M.toll r B :=
  M.inc r fun t z => bit_mono (h t z)

end Deck
end AH.Fibre
