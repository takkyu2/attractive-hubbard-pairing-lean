module

public import Pairing.WipeCalm
public import Pairing.SelectEnds

/-! # An erased bit field is no noisier inside any bin than its successful local witness -/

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
local notation "𝙀" => selectPins A A' δ T₀ test
local notation "𝙁" => selectRaw A A' δ p T₀ test
local notation "𝙏" => (𝙀 G)
local notation "𝙎" => (𝙁 G mode T)
variable {S₁ S₂ : Finset (Coord n)}

theorem selectRaw.calmer (h₁ : Ribbon S₁ A L) (h₂ : Ribbon S₂ A' L)
    (hd : Disjoint S₁ S₂) (he : 𝙎 = U₀) :
    Calmer I T U₀.2.2 A ∧ Calmer I T U₀.2.2 A' :=
  wipe_calm (D₀ := rawList A A' δ p 𝙏 mode T) h₁ h₂ hd (congrArg (fun a => a.2.2) he)

end Passage
end AH.Census.Group.Heat.Motion
