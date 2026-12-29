module

public import Pairing.SelectEnds
public import Pairing.BlankRecord

/-! # Region of the common clock around every retained point -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

open Table.Recorder
variable {T T' : Record X (side n)} {mode : Option Bool} {G G' : Finset X}
    {H₀ : Header X n m} {U₀ : RawKey X n}
    {test : X → X → Option Bool → Route X I A A' → Prop}
    {probe : Record X (side n) → X → Prop} {T₀ : Record X (side n)}
    {front : Option Bool → Record X (side n) → Header X n m}
variable {judge : Header X n m → X → X → Option Bool → Route X I A A' → Prop}
local notation "𝘷" => (sieveKey A A' δ p front judge probe)
variable {α : ι → X} {γ : Y → X} {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ}
local notation "𝚕" => (Set.range α,Set.range γ,T')

def keyZone (π : X → Ω) (ρ : Ω → Ω → ℕ) (N : ℕ) (G : Finset X) (x : X) :=
  ∃ z ∈ G, ρ (π z) (π x) ≤ N

local notation "𝚔" => (keyZone π ρ N G)

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem keyZone.center (h : Veil.Measure ρ) (hx : x ∈ G) : 𝚔 x :=
  ⟨x,hx,(h.self _).trans_le (Nat.zero_le _)⟩

theorem sieveKey.clock (he : 𝘷 none T = (H₀,G,U₀)) : sameClock T U₀.2.2 := by
  rw [← (sieveKey.read he).2.2]
  exact wipe_clock

theorem sieveKey.common (he : 𝘷 none T = (H₀,G,U₀)) : sameClock (blankRecord T) U₀.2.2 :=
  fun u x => ((clock_blank (T := T)).swap u x).trans (sieveKey.clock he u x)

theorem sieveKey.region (he : 𝘷 none T = (H₀,G,𝚕)) (hc : sameClock T H₀.1)
    (hp : ∀ b, probe T (p b)) :
    (∀ i, α i ∈ G) ∧ (∀ j, γ j ∈ G) ∧ (∀ b, p b ∈ G) := by
  have hh := selectRaw.enclosed hc (sieveKey.read he).2.2
  exact ⟨hh.1,hh.2,fun b => sieveKey.admitted he (hp b)⟩

end Passage
end AH.Census.Group.Heat.Motion
