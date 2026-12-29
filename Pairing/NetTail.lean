module

public import Pairing.NetCharge

/-! # Cost of failing a prescribed property certified by finite nets -/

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

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    (hc : ∀ T ∈ E, ∀ c, capped G (Y c) z₀ d A T)
include b hg hd hy hsep hgap ht hf hc


open Heat.Motion

theorem Bounds.net {α : C → Type} [∀ c, Fintype (α c)] {k₀ : ℕ}
    {γ T₀ : C → ℝ}
    {ψ : ∀ c, α c → (Nodes I k₀ × Nodes I k₀) → X → Record X (side n) → ℝ}
    {P₀ : C → Record X (side n) → Prop}
    (h : ∀ c l j, Touch δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (ψ c l j) q r (γ c) (T₀ c) (s c))
    (hr : 0 ≤ r) (he : E' ⊆ E)
    (hpass : ∀ T ∈ E', ∀ c, (∀ l j, ∑ x ∈ Y c, ψ c l j x T ≤ T₀ c) → P₀ c T)
    (hbad : ∀ T ∈ E', ∀ c, ¬P₀ c T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c,
      (Fintype.card (α c) * (2*k₀+1)^(2*Fintype.card I):ℕ) *
      (s c * Real.exp (-(γ c * T₀ c/2))) := by
  let Choices c := α c × (Nodes I k₀ × Nodes I k₀)
  have hh : ∀ T ∈ E', ∀ c, ∃ p : Choices c, T₀ c ≤ ∑ x ∈ Y c, ψ c p.1 p.2 x T := by
    intro T hT c
    by_contra! hn
    exact hbad T hT c (hpass T hT c (fun l j => (hn (l,j)).le))
  apply le_trans (b.probes (α := Choices) (φ₀ := fun c j => ψ c j.1 j.2)
    (γ := fun c _ => γ c) (s₀ := fun c _ => s c) (T₀ := fun c _ => T₀ c)
    hg hd hy hsep hgap ht hf hc (fun c j => h c j.1 j.2) hr he hh)
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro c _
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc' : Fintype.card (Choices c) = Fintype.card (α c)*(2*k₀+1)^(2*Fintype.card I) := by
    unfold Choices
    rw [Fintype.card_prod,node_count]
  rw [hc']

end AH.Sweep.Panel.Collection
