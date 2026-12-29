module

public import Pairing.QuietCore
public import Pairing.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A one-sided estimate in terms of contacts into the erased particles only -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {τ : Type} {T' : Record X N} {A' : τ → Placed (Depth N (width X I)) X}
  {E : Finset σ} [Fintype σ] [Fintype τ]

omit [AddCommGroup X] in
theorem same_diagonal (h : sameClock T T') (z : Placed (Depth N (width X I)) X) :
    diagonalTime I T z = diagonalTime I T' z := by
  cases z with
  | quiet a p => cases p <;> simp [diagonalTime,h.same_track]
  | move => rfl

theorem same_contact (h : sameClock T T') (z y : Placed (Depth N (width X I)) X) :
    contact δ T z y = contact δ T' z y := by
  cases z with
  | move => rfl
  | quiet a p =>
    cases p
    · cases y with
      | move => rfl
      | quiet b q => cases q <;> simp [contact,h.same_track]
    rfl

theorem contact_nn (z y : Placed (Depth N (width X I)) X) : 0 ≤ contact δ T z y := by
  unfold contact
  split
  · split <;> positivity
  exact le_rfl

omit [Fintype σ] in
private theorem sum_keep {α : Type} (P : Finset σ)
    (a : σ → α) (b : τ → α) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : ∀ i ∈ P, a i ∈ Set.range b) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i ∈ P, f (a i) ≤ ∑ j, f (b j) := by
  have h : P.image a ⊆ univ.image b := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj⟩ := hc i hi
    exact mem_image.mpr ⟨_,mem_univ _,hj⟩
  rw [← sum_image ha.injOn,← sum_image hb.injOn]
  exact sum_le_sum_of_subset_of_nonneg h (fun z _ _ => hf z)

local notation "F₀" => (Finset.filter (fun i => i ∉ E) univ)

omit [AddCommGroup X] in
theorem remaining_time (ha : Function.Injective A) (hb : Function.Injective A')
    (h : ∀ a, Placed.quiet a true ∈ Set.range A' → ∃ i, i ∉ E ∧ A i = .quiet a true) :
    ∑ j, diagonalTime I T (A' j) ≤ ∑ i ∈ F₀, diagonalTime I T (A i) := by
  let D := univ.filter fun j => ∃ a, A' j = .quiet a true
  have he : ∑ j ∈ D, diagonalTime I T (A' j) = ∑ j, diagonalTime I T (A' j) := by
    apply sum_subset (subset_univ _)
    intro j hj hn
    cases hh : A' j with
    | move => rfl
    | quiet a p =>
      cases p with
      | false => rfl
      | true => exact (hn (mem_filter.mpr ⟨hj,a,hh⟩)).elim
  rw [← he]
  have hs : D.image A' ⊆ (F₀).image A := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨a,hh⟩ := (mem_filter.mp hj).2
    obtain ⟨i,hi,he⟩ := h a ⟨j,hh⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,he.trans hh.symm⟩
  rw [← sum_image hb.injOn,← sum_image ha.injOn]
  refine sum_le_sum_of_subset_of_nonneg hs ?_
  intro z _ _
  unfold diagonalTime
  split <;> positivity

theorem remaining_contact (ha : Function.Injective A) (hb : Function.Injective A')
    (h : ∀ i ∉ E, A i ∈ Set.range A') (hl : ∀ i ∈ E, (A i).live = true) :
    ∑ i ∈ F₀, ∑ j, contact δ T (A j) (A i) ≤ ∑ i, ∑ j, contact δ T (A' j) (A' i) := by
  have keep (i : σ) (hi : i ∈ F₀) := h i (mem_filter.mp hi).2
  refine le_trans ?_ (sum_keep F₀ A A' ha hb keep
    (fun y => ∑ j, contact δ T (A' j) y) (fun _ => sum_nonneg fun _ _ => contact_nn ..))
  refine sum_le_sum fun i _ => le_trans ?_
    (sum_keep F₀ A A' ha hb keep (fun z => contact δ T z (A i)) (fun _ => contact_nn ..))
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro j hj hn
  have h₁ := hl j (of_not_not fun he => hn (mem_filter.mpr ⟨hj,he⟩))
  cases he : A j with
  | move => rfl
  | quiet a p =>
    rw [he] at h₁
    change p = true at h₁
    subst p
    rfl

end AH.Sweep.Panel
