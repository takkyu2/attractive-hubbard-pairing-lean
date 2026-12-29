module

public import Pairing.HiveSource
public import Pairing.NetBill

/-! # A distinct menu of tests in each region without probabilistic independence -/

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

theorem Bounds.probes {α : C → Type} [∀ c, Fintype (α c)]
    {γ T₀ s₀ : ∀ c, α c → ℝ}
    {φ₀ : ∀ c, α c → X → Record X (side n) → ℝ}
    (h : ∀ c j, Touch δ t U μ β H i G M K L a k D R (S c) (B c) (V c) (Y c)
      a₁ a₂ z₀ E (φ₀ c j) q r (γ c j) (T₀ c j) (s₀ c j))
    (hr : 0 ≤ r) (he : E' ⊆ E)
    (h₁ : ∀ T ∈ E', ∀ c, ∃ j, T₀ c j ≤ ∑ x ∈ Y c, φ₀ c j x T) :
    ∑ T ∈ E', 𝓦 T ≤ 3*Z₀ * ∏ c, ∑ j, s₀ c j * Real.exp (-(γ c j * T₀ c j/2)) := by
  let P (j : ∀ c, α c) (T : Record X (side n)) :=
    ∀ c, T₀ c (j c) ≤ ∑ x ∈ Y c, φ₀ c (j c) x T
  have hn T : 0 ≤ 𝓦 T := mul_nonneg (b.hm T) (sq_nonneg _)
  have hh : ∑ T ∈ E', 𝓦 T ≤
      ∑ j : ∀ c, α c, ∑ T ∈ E'.filter (P j), 𝓦 T := by
    simp only [sum_filter]
    rw [sum_comm (s := (univ : Finset (∀ c, α c)))]
    refine sum_le_sum fun T hT => ?_
    choose j hj using (h₁ T hT)
    have h₀ : P j T := hj
    exact le_trans (le_of_eq (ite_eq_left (e := (0:ℝ)) h₀).symm)
      (single_le_sum (f := fun f => if P f T then 𝓦 T else 0)
        (fun _ _ => by split; exact hn _; exact le_rfl) (mem_univ j))
  rw [Fintype.prod_sum (κ := α),Finset.mul_sum]
  apply hh.trans
  refine sum_le_sum fun j _ => ?_
  exact b.contact (γ := fun c => γ c (j c)) (T₀ := fun c => T₀ c (j c))
    (s := fun c => s₀ c (j c)) (φ := fun c => φ₀ c (j c)) hg hd hy hsep hgap ht hf hc
    (fun c => h c (j c)) hr ((filter_subset _ _).trans he) (fun _ hT => (mem_filter.mp hT).2)

end AH.Sweep.Panel.Collection
