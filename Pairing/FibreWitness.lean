module

public import Pairing.FibrePin
public import Pairing.FibreFlags
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing choices of one witness per requested loss -/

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

theorem witnesses {B : Type} [Fintype B] (U : B → Finset A)
    (P : A → M.Table → M.Flags → Prop) (q : B → A → ℝ)
    (h : ∀ i : (b : B) → ↥(U b), M.toll r (fun t z => ∀ b, P (i b) t z) ≤
      M.norm r * ∏ b, q b (i b)) :
    M.toll r (fun t z => ∀ b, ∃ a ∈ U b, P a t z) ≤ M.norm r * ∏ b, ∑ a ∈ U b, q b a := by
  let W (i : (b : B) → ↥(U b)) := fun t z => bit (∀ b, P (i b) t z)
  have he : ∀ t z, bit (∀ b, ∃ a ∈ U b, P a t z) ≤
      ∑ i : (b : B) → ↥(U b), W i t z := by
    intro t z
    by_cases hh : ∀ b, ∃ a ∈ U b, P a t z
    · choose i hi hp using hh
      refine le_trans ?_ (single_le_sum (f := fun j => W j t z)
        (fun _ _ => bit_nn _) (mem_univ (fun b => ⟨i b,hi b⟩)))
      exact bit_mono fun _ => hp
    rw [bit_false hh]
    exact sum_nonneg fun _ _ => bit_nn _
  refine le_trans (M.inc r he) ?_
  rw [events_sum]
  have hf (b : B) : ∑ a ∈ U b, q b a = ∑ a : ↥(U b), q b a :=
    (Finset.sum_attach (U b) (q b)).symm
  simp_rw [hf]
  rw [Fintype.prod_sum (κ := fun b => ↥(U b)),mul_sum]
  exact sum_le_sum fun i _ => h i

end Deck
end AH.Fibre
