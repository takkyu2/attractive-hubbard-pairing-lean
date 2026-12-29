module

public import Pairing.SelectEnds
public import Pairing.MenuScan
public import Pairing.ThinSelect

/-! # Two-face eligibility for the intrinsic test and the exact table permit -/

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

open AH.Mosaic AH.Mosaic.Atlas
variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {g : Spectral.Grid δ L}
    {b h m₀ : ℕ} {coin : X → Bool} {t β : ℝ}
    {S₁ S₂ : Finset (Coord n)} {α : ι → X} {γ : Y → X}
local notation "🄰" => (Thinning.selected π N (Prod.fst (Prod.snd H₀)) coin)
local notation "🄱" => (Prod.fst (Prod.snd (Prod.snd H₀)))

def endpointPermit (π : X → Ω) (ρ : Ω → Ω → ℕ) (p : Bool → X)
    (b N : ℕ) (coin : X → Bool) (H₀ : Header X n m)
    (x y : X) (s : Option Bool) :=
  x ∈ Thinning.selected π N H₀.2.1 coin ∧ y ∈ H₀.2.2.1 ∧
    Table.Cells.permit (Table.Cells.mk π π (π ∘ p) ρ 1 b) x ⟨y,s⟩

def endpointJudge (g : Spectral.Grid δ L) (A : B → Bin n) (A' : C → Bin n)
    (S₁ S₂ : Finset (Coord n)) (p : Bool → X) (u : B → ℝ) (u' : C → ℝ)
    (t β : ℝ) (h : ℕ) (π : X → Ω) (ρ : Ω → Ω → ℕ) (b N : ℕ)
    (coin : X → Bool) (m₀ : ℕ) (σ D H η : ℝ) (H₀ : Header X n m) :=
  (fullMenu A A' S₁ S₂ H₀.1 p u u' t β h
    (endpointPermit π ρ p b N coin H₀)).issued g m₀ σ D H η

local notation "🄳" => (endpointPermit π ρ p b N coin H₀)

omit [Fintype X] [AddCommGroup X] in
theorem endpointPermit.table (hx : α i ∈ 🄰) (hy : γ l.y ∈ 🄱) :
    🄳 (α i) (γ l.y) l.s ↔
      Table.Cells.permit (Table.Cells.mk (π ∘ α) (π ∘ γ) (π ∘ p) ρ 1 b) i l := by
  rcases l with ⟨k,_|z⟩ <;> exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩

end Passage
end AH.Census.Group.Heat.Motion
