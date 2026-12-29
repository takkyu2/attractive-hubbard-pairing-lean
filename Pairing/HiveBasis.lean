module

public import Pairing.CrossFund
public import Pairing.HiveTail
public import Pairing.FundAll
public import Pairing.RideFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local factorial bounds before choosing rows or summing any external fields -/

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

open Census.Group.Excess Census.Group.Heat

def slack (a₁ a₂ : Fin (side n)) (l : ℕ) {κ : Type} (v w : κ → Fin (side n)) :=
  (∀ j, a₁ ≤ v j ∧ (v j).val ≤ a₁.val + 2*l) ∧
  (∀ j, a₂ ≤ w j ∧ (w j).val ≤ a₂.val + 2*l)

def endpoints {κ X : Type} [Fintype κ] [Fintype X]
    (g : (κ → X) → (κ → X) → Record X (side n) → ℝ)
    (T : Record X (side n)) := ∑ x, ∑ y, g x y T

def Factorial (δ : I → X) (t U μ β H : ℝ) (i : I)
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V Y : Finset X) (a₁ a₂ : Fin (side n))
    (E : Finset (Record X (side n))) (φ : X → Record X (side n) → ℝ)
    (q s : ℝ) (p : X → ℝ) :=
  ∀ (P : Finset X), P ⊆ Y → ∀ (v w' : ↥P → Fin (side n)), slack a₁ a₂ (Fintype.card X) v w' →
    ∃ g : (↥P → X) → (↥P → X) → Record X (side n) → ℝ,
      (∀ x y, Paid δ t U μ β H i G M K L a k D R S B V v w' x y (g x y)
        ((s * ∏ j ∈ P, p j) * Collection.ratio (fun j => cloud G q j.val) x *
          Collection.ratio (fun j => cloud G q j.val) y)) ∧
      ∀ T ∈ E, 0 ≤ (∏ j ∈ P, φ j T) ∧ (∏ j ∈ P, φ j T) ≤ endpoints g T

def labelling (P : C → Finset X) (j : Σ c, ↥(P c)) := j.2.val

omit [Fintype X] [Fintype I] [Fintype C] [Nonempty C] [AddCommGroup X] in
theorem list_inj (hd : ∀ c d, c ≠ d → Disjoint (Y c) (Y d)) (hp : ∀ c, P c ⊆ Y c) :
    Function.Injective (labelling P) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ he
  change x.val = y.val at he
  have hh : c = d := of_not_not fun hn => disjoint_left.mp (hd _ _ hn)
    (hp c x.property) (he.symm ▸ hp d y.property)
  subst d
  exact congrArg (Sigma.mk c) (Subtype.ext he)

omit [Fintype X] [Fintype I] [Nonempty C] [AddCommGroup X] in
theorem list_tax {l : ℕ} (e : Fin l ≃ (Σ c, ↥(P c))) (s : C → ℝ) (p : C → X → ℝ)
    (Z r : ℝ) :
    (∏ c, s c * ∏ j ∈ P c, p c j) * (Z * (2*r^l) + Z*r^l) =
      (3*Z*(∏ c, s c)) * ∏ c, ∏ j ∈ P c, r * p c j := by
  have hl : l = ∑ c, (P c).card := by
    simpa only [Fintype.card_fin,Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr e
  simp only [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,hl]
  ring

end AH.Sweep.Panel.Collection
