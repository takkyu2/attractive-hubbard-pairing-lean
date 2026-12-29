module

public import Pairing.CrossChoice
public import Pairing.HiveLists
import Mathlib.Tactic.Positivity

/-! # Bounds for a simultaneous union of possible local observations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


variable {C : Type} [Fintype C] [Nonempty C] {κ : C → Type} [∀ c, Fintype (κ c)]
    {S B : C → Finset (Label m X)} {V : C → Finset X}
    {v w' : ∀ c, κ c → Fin (side n)} {x y : ∀ c, κ c → X}
    {g : C → Record X (side n) → ℝ} {p : C → ℝ}
local notation "𝓑" => Bounds δ t U μ β ν H b' R L h₀ a m k D
local notation "𝓟" => Paid δ t U μ β H i G M K L a k D R

variable (b : Bounds δ t U μ β ν H b' R L h₀ a m k D) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))


variable {α : C → Type} [∀ c, Fintype (α c)]


include b hg hd in
theorem Bounds.alternatives {s l : ∀ c, α c → κ c → Fin (side n)}
    {u r : ∀ c, α c → κ c → X}
    {E : Finset (Record X (side n))} {P : ∀ c, α c → ℝ}
    {Z Z' : ∀ c, α c → Finset (Label m X)}
    {test : ∀ c, α c → Record X (side n) → Prop}
    (hp : ∀ c j, ∃ g, 𝓟 (Z c j) (Z' c j) (V c) (s c j) (l c j) (u c j) (r c j) g (P c j) ∧
      ∀ T, test c j T → 1 ≤ g T)
    (hn : ∀ c j, 0 ≤ P c j) (hs : stageBudget δ t U μ β i (side n))
    (hu : ∀ j : ∀ c, α c, Function.Injective (row fun c => s c (j c)))
    (hw : ∀ j : ∀ c, α c, Function.Injective (row fun c => l c (j c)))
    (ht : ∀ (j : ∀ c, α c) a d, row (fun c => s c (j c)) a ≠ row (fun c => l c (j c)) d)
    (hf : ∀ T ∈ E, ∀ c, ∃ j, test c j T) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      (∏ c, (∑ j, P c j) * 16^Fintype.card (κ c)) * (2*AH.Z δ t U μ β) := by
  choose g hg' hh using hp
  have h₀ T : 0 ≤ original δ t U μ β i T := mul_nonneg (b.hm T) (sq_nonneg _)
  have h₁ c T : 0 ≤ ∑ j, g c j T := sum_nonneg fun j _ => (hg' c j).nn T
  apply le_trans _ (b.choices hg hd hg' hn hs hu hw ht)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun T _ _ =>
    mul_nonneg (prod_nonneg fun c _ => h₁ c T) (h₀ _))
  refine sum_le_sum fun T hT => le_mul_of_one_le_left (h₀ T) ?_
  rw [← prod_const_one (s := (univ : Finset C))]
  refine prod_le_prod₀ (fun _ _ => zero_le_one) fun c _ => ?_
  obtain ⟨j,hj⟩ := hf T hT c
  exact (hh c j T hj).trans (single_le_sum (fun i _ => (hg' c i).nn T) (mem_univ j))

end AH.Sweep.Panel.Collection
