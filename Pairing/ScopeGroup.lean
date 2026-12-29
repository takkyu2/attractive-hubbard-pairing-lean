module

public import Pairing.ScopeSurvey
import Mathlib.Tactic.Positivity

/-! # Uniform exponential charge after summing the realized menus in all regions -/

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

variable {N : ℕ} {σ₉ C₁ D₂ : ℝ}
local notation "k₉" => netRadius I N C₁
local notation "T₉" => Motion.allowance I N σ₉
local notation "γ₉" => modifier I N σ₉
local notation "ω₉" => netLog I N

theorem Bounds.scan_tail {α : C → Type} [∀ c, Fintype (α c)]
    {ψ : ∀ c, α c → (Nodes I k₉ × Nodes I k₉) → X → Record X (side n) → ℝ}
    {P₀ : C → Record X (side n) → Prop}
    (h : ∀ c l j, Touch δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (ψ c l j) q r γ₉ T₉ (s c))
    (hb : Broad I N σ₉ D₂) (hs : Scanning I N C₁)
    (hmenu : ∀ c, (Fintype.card (α c):ℝ)*s c ≤ Real.exp ω₉)
    (hs₀ : ∀ c, 0 ≤ s c)
    (hr : 0 ≤ r) (he : E' ⊆ E)
    (hpass : ∀ T ∈ E', ∀ c, (∀ l j, ∑ x ∈ Y c, ψ c l j x T ≤ T₉) → P₀ c T)
    (hbad : ∀ T ∈ E', ∀ c, ¬P₀ c T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * (Real.exp (-ω₉))^(Fintype.card C) := by
  apply le_trans (b.net (γ := fun _ => γ₉) (T₀ := fun _ => T₉)
    (ψ := ψ) (P₀ := P₀) hg hd hy hsep hgap ht hf hc h hr he hpass hbad)
  have hz := Z_pos δ t U μ β
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show Fintype.card C = (univ:Finset C).card by simp,← prod_const]
  refine prod_le_prod₀ ?_ (fun c _ => Scanning.loss hb hs (hmenu c))
  intro c _
  have := hs₀ c
  positivity

end AH.Sweep.Panel.Collection
