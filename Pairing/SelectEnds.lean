module

public import Pairing.SelectMenu

/-! # Each registered end has a successful local witness on the final background -/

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
local notation "𝙁" => selectRaw A A' δ p T₀ test
variable {judge : Header X n m → X → X → Option Bool → Route X I A A' → Prop}
local notation "𝘫" => (selectRaw A A' δ p (Prod.fst H₀) (judge H₀))
local notation "𝘷" => (sieveKey A A' δ p front judge probe)
variable {α : ι → X} {γ : Y → X}

theorem selectRaw.enclosed (hc : sameClock T T₀)
    (he : 𝙁 G none T = (Set.range α,Set.range γ,T')) :
    (∀ i, α i ∈ G) ∧ (∀ j, γ j ∈ G) := by
  constructor
  · intro i
    have ha : α i ∈ (𝙁 G none T).1 := by rw [he]; exact Set.mem_range_self i
    obtain ⟨_,_,hx,_⟩ := (selectRaw.names hc).mp ha
    exact hx
  intro j
  have hb : γ j ∈ (𝙁 G none T).2.1 := by rw [he]; exact Set.mem_range_self j
  obtain ⟨_,_,_,hy,_⟩ := (selectRaw.ends hc).mp hb
  exact hy

theorem sieveKey.found (he : 𝘷 none T = (H₀,G,U₀)) (hc : sameClock T H₀.1)
    (hx : probe T x) (hy : probe T y) (hv : ShownRow A A' δ T p (judge H₀) x y none v) :
    x ∈ U₀.1 ∧ y ∈ U₀.2.1 := by
  have hu := (sieveKey.read he).2.2
  rw [← hu]
  exact ⟨(selectRaw.names hc).mpr ⟨y,v,sieveKey.admitted he hx,sieveKey.admitted he hy,hv⟩,
    (selectRaw.ends hc).mpr ⟨x,v,sieveKey.admitted he hx,sieveKey.admitted he hy,hv⟩⟩

theorem sieveKey.ends (he : 𝘷 none T = (H₀,G,U₀)) (hc : sameClock T H₀.1)
    (hx : x ∈ U₀.1 ∨ x ∈ U₀.2.1) :
    ∃ T', front none T' = H₀ ∧ 𝘫 G none T' = U₀ ∧ probe T' x := by
  apply sieveKey.witness he
  rw [← (sieveKey.read he).2.2] at hx
  rcases hx with h|h
  · obtain ⟨_,_,hx,_⟩ := (selectRaw.names hc).mp h
    exact hx
  obtain ⟨_,_,_,hx,_⟩ := (selectRaw.ends hc).mp h
  exact hx

end Passage
end AH.Census.Group.Heat.Motion
