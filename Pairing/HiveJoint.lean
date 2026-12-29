module

public import Pairing.HiveLists
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint exponential moment and joint tail for weighted charges -/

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
    (hs : ∀ c, 0 ≤ s c) (hp : ∀ c j, 0 ≤ p c j)
    (hc : ∀ T ∈ E, ∀ c, capped G (Y c) z₀ d A T)
include b hg hd hy hsep hgap ht hf hs hp hc

variable {γ T₀ : C → ℝ} {f : C → X → Record X (side n) → ℝ}
    (ho : ∀ T ∈ E, ∀ c, ∀ j ∈ Y c, gains γ f c j T ≠ 0 → Wick.Clock.onSpan (finePins I T) (pinSlot X I z₀) j)
    (h : ∀ c, Factorial δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ E (gains γ f c) q (s c) (p c))
    (hr : 0 ≤ r) (hγ : ∀ c, 0 ≤ γ c)
    (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, T₀ c ≤ ∑ j ∈ Y c, f c j T)
include ho h hr hγ he h₁

theorem Bounds.charge :
    ∑ T ∈ E', 𝓦 T ≤ (3*Z₀*(∏ c, s c)) *
    Real.exp ((∑ c, ∑ j ∈ Y c, r * p c j) - ∑ c, γ c * T₀ c) := by
  have hw (T : Record X (side n)) : 0 ≤ 𝓦 T := mul_nonneg (b.hm _) (sq_nonneg _)
  have hz := Z_pos δ t U μ β
  have hcost := prod_nonneg (s := univ) (f := s) fun c _ => hs c
  refine simultaneous γ hw he (by positivity) (p := fun c j => r * p c j)
    (fun c j => mul_nonneg hr (hp c j)) (fun _ => b.factorial hg hd hy hsep hgap ht hf hs hp hc ho h) ?_
  intro T hT
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h₁ _ hT c) (hγ c)

theorem Bounds.rare (hcost : ∀ c, ∑ j ∈ Y c, r*p c j ≤ γ c * T₀ c/2) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, s c * Real.exp (-(γ c * T₀ c/2)) := by
  have hz := Z_pos δ t U μ β
  have hcost' := prod_nonneg (s := univ) (f := s) fun c _ => hs c
  rw [prod_mul_distrib,← Real.exp_sum,← mul_assoc]
  apply (b.charge hg hd hy hsep hgap ht hf hs hp hc ho h hr hγ he h₁).trans
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← sum_sub_distrib]
  exact sum_le_sum fun c _ => by linarith only [hcost c]

end AH.Sweep.Panel.Collection
