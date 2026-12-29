module

public import Pairing.PinReopen

/-! # Restrict the common intrinsic test at both ends of a trajectory -/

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

def selectRoute (test : X → X → Option Bool → Route X I A A' → Prop)
    (G : Finset X) (x y : X) (s : Option Bool) (v : Route X I A A') : Prop :=
  x ∈ G ∧ y ∈ G ∧ test x y s v

def selectPins (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (T₀ : Record X (side n))
    (test : X → X → Option Bool → Route X I A A' → Prop) (G : Finset X) : PinTest X I B C :=
  pinCheck A A' δ T₀ (selectRoute test G)

def selectRaw (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (p : Bool → X)
    (T₀ : Record X (side n)) (test : X → X → Option Bool → Route X I A A' → Prop)
    (G : Finset X) := rawExterior A A' δ p (selectPins A A' δ T₀ test G)

local notation "𝙀" => selectPins A A' δ T₀ test

local notation "𝙁" => selectRaw A A' δ p T₀ test

local notation "𝙏" => (𝙀 G)

local notation "𝙇" => (selectRoute test G)

theorem ShownRow.select (h : ShownRow A A' δ T p test x y s v) (hx : x ∈ G) (hy : y ∈ G) :
    ShownRow A A' δ T p 𝙇 x y s v :=
  ⟨h.step,⟨hx,hy,h.accept⟩,h.left,h.right⟩

theorem ShownRow.forget (h : ShownRow A A' δ T p 𝙇 x y s v) :
    ShownRow A A' δ T p test x y s v :=
  ⟨h.step,h.accept.2.2,h.left,h.right⟩

theorem selectRaw.names (hc : sameClock T T₀) :
    x ∈ (𝙁 G none T).1 ↔ ∃ y v, x ∈ G ∧ y ∈ G ∧ ShownRow A A' δ T p test x y none v := by
  rw [show (𝙁 G none T).1 = Prod.fst '' rawList A A' δ p 𝙏 none T from rfl,
    raw_names,selectPins,pinCheck.closed hc]
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,_,h.accept.1,h.accept.2.1,h.forget⟩,
    fun ⟨_,_,hx,hy,h⟩ => ⟨_,_,h.select hx hy⟩⟩

theorem selectRaw.ends (hc : sameClock T T₀) :
    y ∈ (𝙁 G none T).2.1 ↔ ∃ x v, x ∈ G ∧ y ∈ G ∧ ShownRow A A' δ T p test x y none v := by
  change y ∈ (fun a : Itinerary X => a.2.1) '' rawList A A' δ p 𝙏 none T ↔ _
  rw [selectPins,pinCheck.closure hc]
  constructor
  · rintro ⟨_,⟨x,y,v,h,rfl⟩,rfl⟩
    exact ⟨x,v,h.accept.1,h.accept.2.1,h.forget⟩
  rintro ⟨x,v,hx,hy,h⟩
  exact ⟨_,⟨x,y,v,h.select hx hy,rfl⟩,rfl⟩

end Passage
end AH.Census.Group.Heat.Motion
