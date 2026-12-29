module

public import Pairing.PickPair
import Mathlib.Tactic.Positivity

/-! # A single interface for near-pair, probe and single-site tests -/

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

open Heat.Motion

inductive CheckKind where
  | single
  | probe (l : ℕ)
  | pair (l : ℕ)

def CheckKind.detected (G : Spectral.Grid δ (side w))
    (P Y : Finset X) (f : X → Record X (side n) → Prop) (T : Record X (side n)) :
    CheckKind → Prop
  | single => ∃ x ∈ P, x ∈ Y ∧ f x T
  | probe l => ∃ z ∈ P, ∃ x ∈ Y, mileage G (x-z) ≤ l ∧ f x T
  | pair l => ∃ x ∈ P, x ∈ Y ∧ f x T ∧ ∃ y ∈ Y, y ≠ x ∧ mileage G (y-x) ≤ l ∧ f y T

def CheckKind.cost (d k : ℕ) (s π : ℝ) : CheckKind → ℝ
  | single => k * (s*π)
  | probe l => ((k*(2*l+1)^d):ℕ) * (s*π)
  | pair l => ((k*(2*l+1)^d):ℕ) * (s*π^2)

theorem CheckKind.charged (z : CheckKind) (d k : ℕ) {s π a : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ π) (ha : s ≤ a) :
    0 ≤ z.cost d k s π ∧ z.cost d k s π ≤ z.cost d k a π := by
  cases z <;> simp only [cost] <;> exact ⟨by positivity,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)⟩

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hy : ∀ c d, c ≠ d → Disjoint (Y c) (Y d))
    (hsep : distinctCells G d Y)
    (hgap : a₂.val = a₁.val + 2*short θ (side n)) (ht : a₂.val + 2*Fintype.card X ≤ side n)
    (hf : fundedLists G t U μ β i d q r θ A (side n))
    {π : C → ℝ} {f : C → X → Record X (side n) → Prop}
    (h : ∀ c, Witness δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (f c) q r (s c) (π c)) (hr : 0 ≤ r)
include b hg hd hy hsep hgap ht hf h hr

theorem Bounds.detect (P : C → Finset X) (z : CheckKind) (hA : 2 ≤ A) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, z.detected G (P c) (Y c) (f c) T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, z.cost (Fintype.card I) (P c).card (s c) (π c) := by
  have h₀ := le_trans (by norm_num : (1:ℝ) ≤ 2) hA
  cases z with
  | single => exact b.one hg hd hy hsep hgap ht hf h hr P h₀ he h₁
  | probe l => exact b.probe (l := l) hg hd hy hsep hgap ht hf h hr P h₀ he h₁
  | pair l => exact b.nearby (l := l) hg hd hy hsep hgap ht hf h hr P hA he h₁

end AH.Sweep.Panel.Collection
