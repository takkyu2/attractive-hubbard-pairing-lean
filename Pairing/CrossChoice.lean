module

public import Pairing.CrossDebit

/-! # Summing all local choices when the cut times can vary -/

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
theorem Bounds.choices {s l : ∀ c, α c → κ c → Fin (side n)}
    {u r : ∀ c, α c → κ c → X}
    {U₀ : ∀ c, α c → Record X (side n) → ℝ} {P : ∀ c, α c → ℝ}
    {Z Z' : ∀ c, α c → Finset (Label m X)}
    (hp : ∀ c j, 𝓟 (Z c j) (Z' c j) (V c) (s c j) (l c j) (u c j) (r c j) (U₀ c j) (P c j))
    (hn : ∀ c j, 0 ≤ P c j) (hs : stageBudget δ t U μ β i (side n))
    (hu : ∀ j : ∀ c, α c, Function.Injective (row fun c => s c (j c)))
    (hw : ∀ j : ∀ c, α c, Function.Injective (row fun c => l c (j c)))
    (ht : ∀ (j : ∀ c, α c) a d, row (fun c => s c (j c)) a ≠ row (fun c => l c (j c)) d) :
    ∑ T, (∏ c, ∑ j, U₀ c j T) * original δ t U μ β i T ≤
      (∏ c, (∑ j, P c j) * 16^Fintype.card (κ c)) * (2*AH.Z δ t U μ β) := by
  have eq (T : Record X (side n)) : (∏ c, ∑ j, U₀ c j T) =
      ∑ j : ∀ c, α c, ∏ c, U₀ c (j c) T := Fintype.prod_sum (κ := α) _
  have eq' : (∏ c, (∑ j, P c j) * 16^Fintype.card (κ c)) =
      ∑ j : ∀ c, α c, ∏ c, P c (j c) * 16^Fintype.card (κ c) := by
    simp_rw [Finset.sum_mul]
    exact Fintype.prod_sum (κ := α) _
  simp_rw [eq,eq',Finset.sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun j _ => b.uniform hg hd (fun c => hp c (j c))
    (fun c => hn c _) hs (hu j) (hw j) (ht j)

end AH.Sweep.Panel.Collection
