module

public import Pairing.HiveJoint

/-! # A local charge criterion sufficient for simultaneous large deviations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {Y P V : C → Finset X}
    {S B : C → Finset (Label m X)}
    {a₁ a₂ z₀ : Fin (side n)} {p : C → X → ℝ}
    {E E' : Finset (Record X (side n))} {φ : C → X → Record X (side n) → ℝ}
    {θ r q A : ℝ} {s : C → ℝ} {d : ℕ} [NeZero d]
local notation "𝓦" => original δ t U μ β i
local notation "Z₀" => Z δ t U μ β

open Census.Group.Excess Census.Group.Heat

def Touch (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V Y : Finset X) (a₁ a₂ z₀ : Fin (side n))
    (E : Finset (Record X (side n))) (f : X → Record X (side n) → ℝ)
    (q r γ T₀ s : ℝ) :=
  0 ≤ γ ∧ 0 ≤ s ∧
  (∀ T ∈ E, ∀ j ∈ Y, Heat.Motion.gainTest γ (f j T) ≠ 0 →
    Wick.Clock.onSpan (finePins I T) (pinSlot X I z₀) j) ∧
  ∃ p : X → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j ∈ Y, r*p j ≤ γ*T₀/2) ∧
    Factorial δ t U μ β H i G M K L a k D R S B V Y a₁ a₂ E
      (fun j T => Heat.Motion.gainTest γ (f j T)) q s p

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    (hc : ∀ T ∈ E, ∀ c, capped G (Y c) z₀ d A T)
include b hg hd hy hsep hgap ht hf hc

theorem Bounds.contact {γ T₀ : C → ℝ}
    (h : ∀ c, Touch δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (φ c) q r (γ c) (T₀ c) (s c))
    (hr : 0 ≤ r) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, T₀ c ≤ ∑ j ∈ Y c, φ c j T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, s c * Real.exp (-(γ c * T₀ c/2)) := by
  choose p hp hcost hs using (fun c => (h c).2.2.2)
  exact b.rare (γ := γ) (f := φ) hg hd hy hsep hgap ht hf (fun c => (h c).2.1) hp hc
    (fun T hT c => (h c).2.2.1 T hT) hs hr (fun c => (h c).1) he h₁ hcost

end AH.Sweep.Panel.Collection
