module

public import Pairing.CrossRatio
public import Pairing.MeterLocated
public import Pairing.ThroughLine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common exterior enumeration for two disjoint patches -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace


variable {ι ι' τ τ' κ σ : Type}
  {r c : ι → σ} {r' c' : ι' → σ} {u z : τ → σ} {u' z' : τ' → σ}
  {v w : κ → σ} {M M₁ M₂ M₃ : SqR σ} {χ ψ : σ → ℝ}

def Apart (r : ι → σ) (u : τ → σ) := ∀ i j, r i ≠ u j

theorem Apart.second (h : Apart r u) (i : ι) : r i ∉ Set.range u :=
  fun ⟨j,hj⟩ => h i j hj.symm

theorem Apart.symm (h : Apart r u) : Apart u r := fun j i => Ne.symm (h i j)

theorem Apart.swap (h : Apart r u) (hr : Set.range r = Set.range r')
    (hu : Set.range u = Set.range u') : Apart r' u' := by
  intro i j
  obtain ⟨k,hk⟩ := show r' i ∈ Set.range r by rw [hr]; exact ⟨_,rfl⟩
  obtain ⟨l,hl⟩ := show u' j ∈ Set.range u by rw [hu]; exact ⟨_,rfl⟩
  rw [← hk,← hl]
  exact h k l

theorem Apart.combine (h : Apart r u) (hr : Function.Injective r)
    (hu : Function.Injective u) : Function.Injective (Sum.elim r u) := by
  rintro (i|i) (j|j) he
  · exact congrArg _ (hr he)
  · exact (h i j he).elim
  · exact (h j i he.symm).elim
  exact congrArg _ (hu he)

theorem combined_range (r : ι → σ) (u : τ → σ) :
    Set.range (Sum.elim r u) = Set.range r ∪ Set.range u := by
  ext x
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i,rfl⟩
    exact .inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr j,rfl⟩

theorem Chart.left_out (e : Chart (Sum.elim r u) v) (i : κ) : v i ∉ Set.range r :=
  fun ⟨j,h⟩ => e.away i ⟨.inl j,h⟩

theorem Chart.right_out (e : Chart (Sum.elim r u) v) (i : κ) : v i ∉ Set.range u :=
  fun ⟨j,h⟩ => e.away i ⟨.inr j,h⟩

def Chart.reuse (e : Chart (Sum.elim r u) v)
    (hr : Set.range r = Set.range r') (hu : Set.range u = Set.range u')
    (h : Apart r u) (hi : Function.Injective r') (hj : Function.Injective u') :
    Chart (Sum.elim r' u') v := by
  have he : Set.range (Sum.elim r u) = Set.range (Sum.elim r' u') := by
    rw [combined_range,combined_range,hr,hu]
  have hx := same_chart e.inside ((h.swap hr hu).combine hi hj) he
  exact ⟨hx.choose,hx.choose_spec.1,fun i => (hx.choose_spec.2 i).trans (e.outer i)⟩

end AH.Wick.Patch
