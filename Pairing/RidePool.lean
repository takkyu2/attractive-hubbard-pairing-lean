module

public import Pairing.RideOwner

/-! # The fixed pool removes just the labelled moves in the selected rows -/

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

def startsIn (S₀ : Finset (Coord n)) (P : Block X I n) :=
  ∃ u, P.lower.lo = pinSlot X I u ∧ Wire.zIndex n u ∈ S₀

def staticPool (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n))
    (E : Finset X) : Finset (Block X I n) :=
  univ.filter fun P => watched δ S D T L P ∧ (∃ s d, P = .move s d) ∧
    (startsIn S₀ P → ∀ z ∈ E, ¬ assignedTo δ S D T L v P z)

local notation "𝝙" => (staticPool δ S D T L v S₀ E)

theorem staticPool.mem : P ∈ 𝝙 ↔ ℳ P ∧ (∃ s d, P = .move s d) ∧
    (startsIn S₀ P → ∀ z ∈ E, ¬ 𝝖 P z) := by
  simp only [staticPool,mem_filter,mem_univ,true_and]

theorem staticPool.visible : visibleMoves δ S D T L 𝝙 := by
  intro P' hP
  obtain ⟨h,h',_⟩ := staticPool.mem.mp hP
  exact ⟨h,h'⟩

theorem staticPool.away (ha : 𝝖 P z) (hz : z ∈ E) (hp : startsIn S₀ P) : P ∉ 𝝙 :=
  fun h₀ => (staticPool.mem.mp h₀).2.2 hp _ hz ha

end AH.Census.Group
