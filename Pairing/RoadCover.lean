module

public import Pairing.RoadRead

/-! # No occupied pin is lost by using just the two boundary samples -/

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

local notation "𝕣" => (Traffic.wall 𝕙)

variable {z : J → X} {m : J → Word B I}

def ContinuousPin (T : Record X (side n)) (A : B → Bin n)
    (φ : Node X I (side n) → ℝ) (V : X → Prop) :=
  ∀ b (u : Fin (side n)) x p, V x → (A b).first ≤ u.val → u.val < (A b).stop →
    atPin (finePins I T) (pinSlot X I u) x p → φ (pinSlot X I u,x) ≠ 0 →
      Detected T φ (A b) x false ∨ Detected T φ (A b) x true

local notation "𝖆" => (ContinuousPin T A φ V)

theorem Road.covers (r : 𝕔) (hc : 𝖆) : Covers T φ 𝕙 A := by
  intro b' u' x' q' h₁ h₂ hp hn
  have ha : (Traffic.here 𝕙 (A b').first x' = true ∨
      Traffic.here 𝕙 ((A b').first+1) x' = true) := by
    rw [Road.pre r,Road.post r]
    by_cases hx : V x'
    · exact (hc b' u' x' q' hx h₁ h₂ hp hn).imp id Or.inl
    exact .inr (.inr hx)
  constructor
  · rcases ha with h|h
    · exact ⟨(A b').first,by simp,h⟩
    exact ⟨(A b').first+1,by simp,h⟩
  intro k' hk
  by_cases hw : 𝕣 b' x'
  · exact .inr hw
  have hv : V x' := of_not_not fun h => hw (.inr (.inl h))
  have he : Detected T φ (A b') x' false ↔ Detected T φ (A b') x' true :=
    of_not_not fun h => hw (.inr (.inr (.inl h)))
  have hi := (hc b' u' x' q' hv h₁ h₂ hp hn).elim id he.mpr
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact .inl ((Road.pre r).mpr hi)
  exact .inl ((Road.post r).mpr (.inl (he.mp hi)))

end AH.Census.Group.Heat.Motion.Passage
