module

public import Pairing.RoadReflect
public import Pairing.GuardData

/-! # A cover of local observations suffices for both global traffic fields -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {n : ℕ} {I B X J : Type} [Fintype I] [Fintype B] [Fintype X] [AddCommGroup X]
    {δ : I → X} {A : B → Bin n} {T : Record X (side n)}
    {φ : Node X I (side n) → ℝ} {S : Finset (Coord n)} {L : ℕ} {b b' : B}
    {u : Fin (side n)} {i i' k : ℕ} {p q : Bool} {x y : X} {V W : X → Prop}
    {base : Finset (Block X I n)}
local notation "𝕔" => (Ribbon S A L)
local notation "𝕙" => (Road δ T A φ base V)
local notation "𝕡" => (Pulse.physical I T φ)

variable {z : J → X} {m : J → Word B I}
local notation "𝖆" => (ContinuousPin T A φ V)

variable {C : Type} [Fintype C] {A' : C → Bin n} {S' : Finset (Coord n)}
local notation "𝖍" => (Road δ T A' φ base V)

omit [Fintype B] in
theorem ContinuousPin.localize (h : ∀ x, V x → ∃ W : X → Prop, W x ∧ ContinuousPin T A φ W) :
    𝖆 := by
  intro b' u' x' p' hx
  obtain ⟨W',hw,hc⟩ := h x' hx
  exact hc b' u' x' p' hw

theorem Road.surround (r : 𝕔) (r' : Ribbon S' A' L) (hf : 𝕡)
    (h : ∀ x, V x → ∃ W : X → Prop, W x ∧ ContinuousPin T A φ W ∧ ContinuousPin T A' φ W) :
    Surroundings δ T A A' 𝕙 𝖍 φ base := by
  refine ⟨hf,Road.covers r (ContinuousPin.localize ?_),
    Road.covers r' (ContinuousPin.localize ?_),Road.screen,Road.screen,Road.edges,Road.edges⟩
  · intro x' hx
    obtain ⟨W',hw,hc,_⟩ := h _ hx
    exact ⟨W',hw,hc⟩
  intro x' hx
  obtain ⟨W',hw,_,hc⟩ := h _ hx
  exact ⟨W',hw,hc⟩

end AH.Census.Group.Heat.Motion.Passage
