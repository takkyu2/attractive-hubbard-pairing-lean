module

public import Pairing.CropBill

/-! # A product estimate for failures of spatial confinement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


variable {C B : Type} [Fintype C] [Nonempty C] [Fintype B] {P : Finset (B × B)}
    {V : C → Finset X} {v : B → ℝ} {p : C → ℝ} {s l : C → ↥P → Fin (side n)}
    {Z Z' : C → ↥P → Finset (Label m X)}
    {E : Finset (Record X (side n))}
local notation "𝓟" => Paid δ t U μ β H i G M K L a k D R
variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))

open Heat Heat.Motion

def FlightCover (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D m : ℕ) (R : Finset (Coord n))
    (V : Finset X) (U₀ : B → Bin n) (P : Finset (B × B)) (p : ℝ)
    (E : Finset (Record X (side n))) :=
  ∃ (s l : ↥P → Fin (side n)) (Z Z' : ↥P → Finset (Label m X))
      (test : ↥P → X → X → Record X (side n) → Prop),
    (∀ j, (s j).val + 2*Fintype.card X ≤ side n ∧ (l j).val + 2*Fintype.card X ≤ side n) ∧
    (∀ j, CanFly δ t U μ β H i G M K L a k D R (Z j) (Z' j) V (s j) (l j)
      (p * (debit I (Heat.ticks U₀ (β*scale t U) j.val.1) *
        debit I (Heat.ticks U₀ (β*scale t U) j.val.2))) (test j)) ∧
    ∀ T ∈ E, ∃ j, ∃ x ∈ V, ∃ y ∈ V, test j x y T

include b hg hd in
theorem Bounds.loss {U₀ : B → Bin n} (h₀ : fills R U₀) (h₁ : ∀ c, (V c).Nonempty)
    (hn : ∀ c, 0 ≤ p c) (hs : stageBudget δ t U μ β i (side n))
    (h : ∀ c, FlightCover δ t U μ β H i G M K L a k D m R (V c) U₀ P (p c) E) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      (∏ c, ((V c).card:ℝ) ^ 2 * p c * (debit I H)^2 * 16) * (2*AH.Z δ t U μ β) := by
  choose s l Z Z' test ha hb hc using h
  exact b.escapes hg hd h₀ h₁ ha hb hn hs (fun T hT c => hc c T hT)

end AH.Sweep.Panel.Collection
