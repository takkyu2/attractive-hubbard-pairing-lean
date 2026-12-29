module

public import Pairing.RideWindow

/-! # Keep the actual ports and the initial law on a bounded stock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}

variable {j₁ : κ}

variable {z₇ : κ → X}

variable {Y₅ : X → Prop} {Y₁ : Finset (Strip X I (side n))}
local notation "𝞷" => (closeStock δ S D T L t U μ β Y₅)

variable (g₈ : Convoy δ S D T L v v₁ v₂ d₁ d₂ S₁ S₂ t U μ β α γ p₀ r)
local notation "𝞽" => (univ.image g₈.atMid)
local notation "𝞾" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝞽)
local notation "𝞿" => (mute δ S D T L v v₁ v₂ 𝞽)
local notation "𝟀" => (Fixed δ T t U μ β 𝞷 𝞾 g₈.ports L)
local notation "𝟁" => (InitialLaw 𝞷 𝞾 g₈.ports 𝞿)

theorem shows.site (hs : Pulse.shows I T s σ₀) : s.site = σ₀.2 := by
  obtain ⟨j,rfl⟩ := hs.2
  rfl

theorem Convoy.localize (hx : ∀ j, Y₅ (α j)) (hy : ∀ j, Y₅ (γ (r j)))
    (hp : ∀ b, Y₅ (p₀ b)) : 𝟀 ∧ 𝟁 := by
  have hh := g₈.geom.shows
  refine ⟨closeStock.fixed g₈.fixed ⟨?_,?_,?_,?_⟩,
    fun _ hs => g₈.initial _ (closeStock.sub hs)⟩
  · intro j
    rw [shows.site (hh.early j)]
    exact hx j
  · intro j
    obtain ⟨k,rfl⟩ := r.surjective j
    rw [shows.site (hh.late _)]
    exact hy k
  · intro b
    rw [shows.site (hh.gain b)]
    exact hp (!b)
  intro b
  rw [shows.site (hh.loss b)]
  exact hp b

end AH.Census.Group
