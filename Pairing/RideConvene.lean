module

public import Pairing.RideTicket

/-! # Nonoverlap of the arrivals and the simultaneous recovery of the original electron record -/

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
local notation "t₀" => pinSlot X I

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝛" => (pinSlot X I v₁)
local notation "𝝜" => (pinSlot X I v₂)
local notation "𝝞" => (pinSlot X I v)

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}
local notation "𝝪" => (univ.image ρ)
local notation "𝝫" => (mute δ S D T L v v₁ v₂ 𝝪)

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}
local notation "𝝷" => (Fibre.line r (fun _ => none))

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}
local notation "𝞎" => (terminals I α γ p₀ (t₀ v₁) (t₀ v) (t₀ v₂))
local notation "𝞏" => (IsPort δ S D T L t U μ β)

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}
local notation "𝞠" => (D ∘ d₁)
local notation "𝞡" => (D ∘ d₂)
local notation "𝞢" => (Within X I S₁ 𝝛 𝝞)
local notation "𝞣" => (Within X I S₂ 𝝞 𝝜)
local notation "𝞤" => (Strips T 𝞠 𝞡 S₁ S₂ L 𝝛 𝝞 𝝜 α γ p₀)
local notation "𝞥" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝝪)
local notation "𝞦" => (Fixed δ T t U μ β 𝝾 𝞥)
local notation "𝞧" => (InitialLaw 𝝾 𝞥)

variable {j₁ : κ}
local notation "𝞬" => (satchel δ S D T L v (joinedBand S₁ S₂))
local notation "𝞮" => (Boarded δ S D T L v v₁ v₂ S₁ S₂ t U μ β α γ p₀ r)
local notation "𝞲" => (𝞬 ∘ ρ)
local notation "𝞳" => (rider 𝞎 𝝷 𝞲)
local notation "𝞴" => (overlay 𝝫 𝞳 univ)

variable {z₇ : κ → X}

omit [Fintype κ] [Fintype Ω] in
theorem Boarded.distinct (hx : Function.Injective α) (hh : ∀ j, 𝞮 j (z₇ j)) :
    Function.Injective z₇ ∧ Function.Injective γ := by
  constructor
  · intro j k he
    have ha := (hh j).midway
    rw [he] at ha
    exact hx (ha.origin (hh k).midway)
  intro a b he
  obtain ⟨j,rfl⟩ := r.surjective a
  obtain ⟨k,rfl⟩ := r.surjective b
  have ha := (hh j).arriving
  rw [he] at ha
  exact congrArg r (hx (ha.origin (hh k).arriving))

omit [Fintype κ] [Fintype Ω] in
theorem Boarded.ports (hh : ∀ j, 𝞮 j (z₇ j)) (hp : ∀ b, 𝞏 (𝝞,p₀ b)) :
    AllPorts 𝞎 𝞏 := by
  refine ⟨fun j => (hh j).early,?_,fun b => hp (!b),hp⟩
  intro y
  obtain ⟨j,rfl⟩ := r.surjective y
  exact (hh j).late

omit [Fintype Ω] in
theorem Boarded.restore (hh : ∀ j, 𝞮 j (ρ j)) :
    Pulse.separate 𝞥 𝞲 univ ∧ joinMoves 𝞥 𝞲 univ = 𝝮 ∧ pinned I T 𝞴 ∧ paint I T 𝞴 = T :=
  ⟨Tally.separate (fun _ => satchel_correct),Tally.recover (fun _ => satchel_correct),
    Inked.overlay (fun j => (hh j).marked 𝞲 rfl)⟩

theorem Boarded.convene (r₀ : Ribbon S D L) (h₁ : Ribbon S₁ 𝞠 L) (h₂ : Ribbon S₂ 𝞡 L)
    (e₁ : 𝞢) (e₂ : 𝞣) (a₁ : twoBins 𝞠) (a₂ : twoBins 𝞡)
    (hx : Function.Injective α) (hh : ∀ j, 𝞮 j (ρ j)) (hp : ∀ b, 𝞏 (𝝞,p₀ b)) :
    ∃ C' : Socket κ Ω (Strip X I (side n)), 𝞤 C' ∧ 𝞦 C' L ∧ 𝞧 C' 𝝫 :=
  IsPort.foundation (parts := 𝞲) r₀ h₁ h₂ e₁ e₂ a₁ a₂ hx
    (Boarded.distinct hx hh).2 (Boarded.ports hh hp)
    (fun _ => satchel_correct) (fun j => (hh j).marked 𝞲 rfl)

end AH.Census.Group
