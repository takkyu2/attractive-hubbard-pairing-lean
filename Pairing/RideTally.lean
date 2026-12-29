module

public import Pairing.RideRegain
public import Pairing.PulseStock

/-! # The original move set partitions into the fixed pool and the labelled contributions -/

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
local notation "ℳ" => watched δ S D T L

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝖" => (assignedTo δ S D T L v)

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}
local notation "𝝪" => (univ.image ρ)

variable {parts : κ → Finset (Block X I n)}
local notation "𝝰" => (staticPool δ S D T L v S₀ 𝝪)
local notation "𝝱" => (Pulse.joinMoves 𝝰 parts univ)

def movePool (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) : Finset (Block X I n) :=
  univ.filter fun P => watched δ S D T L P ∧ Pulse.moves P

def Tally (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n))
    (z : X) (G₁ : Finset (Block X I n)) :=
  ∀ P, P ∈ G₁ ↔ Pulse.moves P ∧ startsIn S₀ P ∧ assignedTo δ S D T L v P z

local notation "𝝮" => (movePool δ S D T L)
local notation "𝝯" => (Tally δ S D T L v S₀)

theorem assignedTo.watched (h₁ : 𝝖 P z) : ℳ P := by
  obtain ⟨_,j,_,_,rfl⟩ := h₁
  exact j.property

theorem movePool.mem : P ∈ 𝝮 ↔ ℳ P ∧ Pulse.moves P := by
  simp only [movePool,mem_filter,mem_univ,true_and]

theorem Tally.separate (h₁ : ∀ j, 𝝯 (ρ j) (parts j)) :
    Pulse.separate 𝝰 parts univ := by
  constructor
  · intro j _
    apply disjoint_left.mpr
    intro P' hp ha
    obtain ⟨_,hs,ho⟩ := (h₁ j P').mp ha
    exact staticPool.away ho (mem_image_of_mem ρ (mem_univ j)) hs hp
  intro i _ j _ hn
  exact disjoint_left.mpr fun P' ha hb =>
    hn (ρ.injective (((h₁ i P').mp ha).2.2.unique ((h₁ j P').mp hb).2.2))

theorem Tally.recover (h₁ : ∀ j, 𝝯 (ρ j) (parts j)) : 𝝱 = 𝝮 := by
  ext P'
  rw [movePool.mem,Pulse.joinMoves,mem_union,staticPool.mem,mem_biUnion]
  constructor
  · rintro (⟨hw,hm,_⟩|⟨j,_,hj⟩)
    · exact ⟨hw,hm⟩
    obtain ⟨hm,_,ho⟩ := (h₁ j P').mp hj
    exact ⟨ho.watched,hm⟩
  rintro ⟨hw,hm⟩
  by_cases hu : ∃ j, P' ∈ parts j
  · obtain ⟨j,hj⟩ := hu
    exact .inr ⟨j,mem_univ _,hj⟩
  left
  refine ⟨hw,hm,?_⟩
  intro hs z' hz ho
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact hu ⟨j,(h₁ j P').mpr ⟨hm,hs,ho⟩⟩

end AH.Census.Group
