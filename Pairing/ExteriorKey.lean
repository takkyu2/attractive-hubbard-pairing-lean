module

public import Pairing.FlatElection

/-! # Recover the endpoints and the entire background record from the raw electronic output -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
variable {r : Route X I A A'} {D : Finset X} {tag : Option Bool}
    {rows : ι → Route X I A A'} {s₁ : ι → Option Bool} {β₁ : ι → X}
    {S₁ S₂ : Finset (Coord n)}
local notation "𝕄" => manifestAt A A' δ T' mid
local notation "𝕀" => Finset.image α Z

def countedAt (A : B → Bin n) (A' : C → Bin n) (S₁ S₂ : Finset (Coord n))
    (δ : I → X) (T : Record X (side n)) (mid : Bool → X) (x : X) (v : Fin (side n)) (y : X) : ℝ :=
  match manifestAt A A' δ T mid x with
  | none => 0
  | some (_,_,r) =>
    if Wire.zIndex n v ∈ S₁ then Wire.pin (location A δ x r.1.2.2.1 r.2.1 v) y
    else if Wire.zIndex n v ∈ S₂ then Wire.pin (location A' δ r.1.2.1 r.1.2.2.2 r.2.2 v) y
    else 0

def stripRows (A : B → Bin n) (A' : C → Bin n) (S₁ S₂ : Finset (Coord n))
    (δ : I → X) (T : Record X (side n)) (mid : Bool → X) (D : Finset X) : Record X (side n) :=
  fun v => (T v).map fun p =>
    (p.1,decide (bit p.2 - ∑ x ∈ D, countedAt A A' S₁ S₂ δ T mid x v p.1 = 1))

def finishList (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (mid : Bool → X) (D : Finset X) : Finset X :=
  univ.filter fun y => ∃ x ∈ D, ∃ tag r, manifestAt A A' δ T mid x = some (tag,y,r)

def exteriorKey (A : B → Bin n) (A' : C → Bin n) (S₁ S₂ : Finset (Coord n))
    (δ : I → X) (mid : Bool → X) (test : PinTest X I B C) (mode : Option Bool)
    (T : Record X (side n)) : Finset X × Finset X × Record X (side n) :=
  let D := univ.filter (enrolled A A' δ mid test mode T)
  (D,finishList A A' δ T mid D,stripRows A A' S₁ S₂ δ T mid D)

local notation "𝕐" => finishList A A' δ T' mid

local notation "𝕃" => countedAt A A' S₁ S₂ δ T' mid

theorem Follows.count (h : Follows S₁ S₂ δ x r φ) (he : 𝕄 x = some (tag,y,r))
    (v : Fin (side n)) (z : X) : 𝕃 x v z = φ (π₀ v,z) := by
  rw [countedAt,he]
  by_cases ha : Wire.zIndex n v ∈ S₁
  · simp [ha,h.first v z ha]
  by_cases hb : Wire.zIndex n v ∈ S₂
  · simp [ha,hb,h.last v z hb]
  simp [ha,hb,h.outside v z ha hb]

theorem finish_image (he : ∀ i ∈ Z, 𝕄 (α i) = some (s₁ i,β₁ i,rows i)) :
    𝕐 𝕀 = Z.image β₁ := by
  ext y
  simp only [finishList,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,_,hh⟩
    exact ⟨i,hi,congrArg (fun q => q.2.1) (Option.some.inj ((he i hi).symm.trans hh))⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨i,hi,rfl⟩,_,_,he _ hi⟩

end AH.Census.Group.Heat.Motion.Passage
