module

public import Pairing.EndpointPermit

/-! # Every registered name is elected and both faces are actual occupied sites -/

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
local notation "🄳" => (endpointPermit π ρ p b N coin H₀)
local notation "🄵" => (endpointJudge (m := m) g A A' S₁ S₂ p u u' t β h π ρ b N coin m₀ σ D H η)
local notation "🄷" => (selectRaw A A' δ p (Prod.fst H₀) (🄵 H₀))

theorem endpointJudge.faces (hc : sameClock T H₀.1) (hr : 🄷 G none T = U₀) :
    (∀ x ∈ U₀.1, x ∈ 🄰 ∧ ∃ y ∈ U₀.2.1, ρ (π x) (π y) ≤ b) ∧
    (∀ y ∈ U₀.2.1, y ∈ 🄱 ∧ ∃ x ∈ U₀.1, ρ (π x) (π y) ≤ b) := by
  subst U₀
  constructor
  · intro x hx
    obtain ⟨y,v,hx',hy',hv⟩ := (selectRaw.names hc).mp hx
    exact ⟨hv.accept.1.1,y,(selectRaw.ends hc).mpr ⟨x,v,hx',hy',hv⟩,hv.accept.1.2.2⟩
  intro y hy
  obtain ⟨x,v,hx',hy',hv⟩ := (selectRaw.ends hc).mp hy
  exact ⟨hv.accept.1.2.1,x,(selectRaw.names hc).mpr ⟨y,v,hx',hy',hv⟩,hv.accept.1.2.2⟩

theorem endpointJudge.permit (hc : sameClock T H₀.1)
    (hr : 🄷 G none T = (Set.range α,Set.range γ,T')) (i : ι) (l : Pick Y) :
    🄳 (α i) (γ l.y) l.s ↔
      Table.Cells.permit (Table.Cells.mk (π ∘ α) (π ∘ γ) (π ∘ p) ρ 1 b) i l :=
  endpointPermit.table ((endpointJudge.faces hc hr).1 _ (Set.mem_range_self i)).1
    ((endpointJudge.faces hc hr).2 _ (Set.mem_range_self l.y)).1

end Passage
end AH.Census.Group.Heat.Motion
