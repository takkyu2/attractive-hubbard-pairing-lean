module

public import Pairing.FlatPins
public import Pairing.LabelPin

/-! # An individual decision may use every pin on the actual path -/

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
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}

abbrev PinTest (X I B C : Type) :=
  X → X → Option Bool → Trip X B C I →
    (B → ℕ → ℕ → Bool → Prop) → (C → ℕ → ℕ → Bool → Prop) → Prop

def inspect (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (P : PinTest X I B C) (T : Record X (side n))
    (x y : X) (s : Option Bool) (v : Trip X B C I) :=
  P x y s v (rowPins A δ T x v.2.2.1) (rowPins A' δ T v.2.1 v.2.2.2)

def enrolled (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (mid : Bool → X)
    (P : PinTest X I B C) (mode : Option Bool) (T : Record X (side n)) (x : X) :=
  nominees δ (first A) (first A') (recorded I T A) (recorded I T A') mid
    (inspect A A' δ P T) mode x

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem gate_shut : gateUsed (Label.shut ι) Z none := by
  intro z
  simp [Label.shut]

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem gate_cut (hi : i ∈ Z) (z : Bool) : gateUsed (Label.cut i z) Z (some z) := by
  intro a
  constructor
  · rintro ⟨j,_,hh⟩
    unfold Label.cut at hh
    split at hh
    · exact hh
    contradiction
  rintro h
  exact ⟨i,hi,by simpa [Label.cut] using h⟩

end AH.Census.Group.Heat.Motion.Passage
