module

public import Pairing.HazeFlags
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charges for simultaneous long-range determinant failures at disjoint spots -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

namespace FlagsAt
variable {M} (h : M.FlagsAt d a)

omit [Fintype C] in
theorem disjoint {s t : Spot C} (hs : Veil.separate d s t) :
    Disjoint (M.watch h.span s) (M.watch h.span t) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨hl,hv⟩ := M.watches.mp he
  obtain ⟨hl',hv'⟩ := M.watches.mp he'
  have hc := h.close e _ _ hv hv'
  unfold Veil.separate Veil.rad at hs
  omega

omit [Fintype C] in
theorem paid (r : M.Perm) (S : Finset (Spot C)) (hs : pack d S) :
    M.toll r (fun _ z => ∀ s ∈ S, h.lit z s) ≤ M.norm r * Veil.fee a S := by
  let U := fun i : ↥S => M.watch h.span i.val
  have hd : ∀ s t : ↥S, s ≠ t → Disjoint (U s) (U t) :=
    fun s t hst => h.disjoint (hs _ s.property _ t.property fun e => hst (Subtype.ext e))
  refine le_trans (M.sub r (B := fun _ z => ∀ s : ↥S, ∃ e ∈ U s, z e = true)
    (fun _ _ he s => he _ s.property)) ?_
  refine le_trans (M.boxes r U hd) ?_
  apply mul_le_mul_of_nonneg_left _ (M.norm_nn _)
  rw [Veil.fee,← prod_attach S (fun s => a^Veil.rad s)]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun e _ =>
    mul_nonneg (by norm_num) (h.nn e)) fun i _ => h.cost i.val

end FlagsAt
end Deck
end AH.Fibre
