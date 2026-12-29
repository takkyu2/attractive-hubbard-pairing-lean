module

public import Pairing.NetPlan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both clocks and both time orientations pass the menu conditions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {I X V : Type} [Fintype I] [Fintype V] [AddCommGroup X]
    {δ : I → X} {f g : V → ℕ} {u v : V → ℝ}
    {z : X} {a b : Word V I} {σ : ℝ}
local notation "V₀" => (Word V I)
local notation "𝓑" => (Bool × Bool)
local notation "𝓒" => (NetPlan.select δ f g u v z)

omit [Fintype I] in
theorem NetPlan.valid (hf : Function.Injective f) (hg : Function.Injective g)
    (h₁ : ∀ j, 0 ≤ u j) (h₂ : ∀ j, 0 ≤ v j) (h₃ : ∀ j, u j ≤ 1) (h₄ : ∀ j, v j ≤ 1)
    (hu : 0 < ∑ j, u j) (hv : 0 < ∑ j, v j) (hu' : (∑ j, u j) ≤ 4*σ^2)
    (hv' : (∑ j, v j) ≤ 4*σ^2) (l : 𝓑) : Valid u v σ (𝓒 l) := by
  have ha : Motion.samples (fun a _ : V₀ => a) u v u :=
    fun j => .inl ⟨j,le_rfl,fun _ _ => le_rfl⟩
  have hb : Motion.samples (fun _ b : V₀ => b) u v v :=
    fun j => .inr ⟨j,le_rfl,fun _ _ => le_rfl⟩
  rcases l with ⟨_|_,_|_⟩
  · exact ⟨hf,h₁,h₃,ha,hu,hu'⟩
  · exact ⟨opposite_inj hf,h₁,h₃,ha,hu,hu'⟩
  · exact ⟨hg,h₂,h₄,hb,hv,hv'⟩
  exact ⟨opposite_inj hg,h₂,h₄,hb,hv,hv'⟩

end AH.Census.Group
