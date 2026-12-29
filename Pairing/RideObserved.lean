module

public import Pairing.RideSocket
public import Pairing.GuardData

/-! # Every pooled port is observed in every bin of either half -/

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

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}
local notation "𝞎" => (terminals I α γ p₀ (t₀ v₁) (t₀ v) (t₀ v₂))
local notation "𝞏" => (IsPort δ S D T L t U μ β)

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}
local notation "𝞠" => (D ∘ d₁)
local notation "𝞡" => (D ∘ d₂)

theorem guardStock.observed (r₀ : Ribbon S D L) (hs : s ∈ 𝝾) : Observed T D s.site := by
  obtain ⟨k,hk⟩ := mem_stock.mp (guardStock.sub hs)
  obtain ⟨P',W₁,_,_,g,_,he,hl⟩ := k
  have hx : s.site ∈ W₁ := by
    cases P' with
    | quiet a p' =>
      change s = a at hk
      subst s
      exact he.1
    | move a e =>
      change s = a ∨ s = e at hk
      rcases hk with rfl | rfl
      · exact hl.1
      exact he.1
  intro i
  obtain ⟨l,p',hi,hp,_⟩ := first_read (c' := (⟨s.site,hx⟩ : ↥W₁))
    (g.layout.sub i) (r₀.long i) (g.read.pins i) rfl
  exact ⟨l,p',hi,hp⟩

theorem IsPort.reads (r₀ : Ribbon S D L) (hp : 𝞏 σ₀) : Observed T D σ₀.2 := by
  obtain ⟨s',hs,_,ht⟩ := hp
  rw [← (holds_iff.mp ht).1]
  exact guardStock.observed r₀ hs.1

omit [Fintype κ] [Fintype Ω] [Fintype V] [Fintype V'] in
theorem IsPort.seen (r₀ : Ribbon S D L) (hp : AllPorts 𝞎 𝞏) : seenEnds T 𝞠 𝞡 α γ p₀ := by
  intro x' hx
  have hh : Observed T D x' := by
    rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact IsPort.reads r₀ (hp.1 i)
    · exact IsPort.reads r₀ (hp.2.1 i)
    exact IsPort.reads r₀ (hp.2.2.2 i)
  exact ⟨fun i => hh (d₁ i),fun i => hh (d₂ i)⟩

end AH.Census.Group
