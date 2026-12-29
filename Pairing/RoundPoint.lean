module

public import Pairing.RoundBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Every observed site is recorded at a move or the last bin of the unit interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "t₀" => timed d u
local notation "s₀" => (fun b => before d (d b))

variable {J : ℝ}

theorem first_out (h : S ∈ cuts d) (ht : elapsed u S < Θ) :
    ∃ b, S = s₀ b := by
  have he : (univ \ S).Nonempty := by
    by_contra! hn
    have hs : S = univ := univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp hn)
    exact ht.ne (by rw [hs]; rfl)
  obtain ⟨b,hb,hmin⟩ := exists_min_image _ d he
  obtain ⟨_,k,rfl⟩ := mem_filter.mp h
  have hk : k ≤ d b := le_of_not_gt fun h => (mem_sdiff.mp hb).2
    (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨b,Subset.antisymm (before_le _ hk) ?_⟩
  intro j hj
  by_contra hn
  exact ((mem_filter.mp hj).2).not_ge (hmin _ (mem_sdiff.mpr ⟨mem_univ _,hn⟩))

theorem last_exists (d : B → ℕ) (u : B → ℝ) (b : B) :
    ∃ j, d b ≤ d j ∧ ⌊timed d u j⌋₊ = ⌊timed d u b⌋₊ ∧ finalBin d u j := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (clockBlock d u ⌊timed d u b⌋₊) d ⟨b,at_block b⟩
  refine ⟨j,hm b (at_block b),(mem_filter.mp hj).2,?_⟩
  unfold finalBin
  rw [(mem_filter.mp hj).2]
  exact hm

omit [Fintype I] in
theorem next_paid (hu : ∀ b, 0 ≤ u b) (h : S ∈ cuts d)
    (ht : elapsed u S < Θ) (w : Word B I) :
    ∃ b, S ⊆ s₀ b ∧ t₀ b - elapsed u S ≤ 1 ∧ (finalBin d u b ∨ w b ≠ none) ∧
      ∀ i ∈ (s₀ b) \ S, w i = none := by
  obtain ⟨b,rfl⟩ := first_out h ht
  obtain ⟨j,hj,hj',hf⟩ := last_exists d u b
  let P := univ.filter fun i => d b ≤ d i ∧ (finalBin d u i ∨ w i ≠ none)
  have he : j ∈ P := mem_filter.mpr ⟨mem_univ _,hj,.inl hf⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image P d ⟨j,he⟩
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
  refine ⟨k,before_le _ ha,?_,hb,?_⟩
  · have hc := elapsed_mono hu (before_le d (hmin j he))
    change t₀ k ≤ t₀ j at hc
    have hh := Nat.lt_floor_add_one (t₀ j)
    rw [hj'] at hh
    change t₀ k - t₀ b ≤ 1
    linarith only [hc,hh,Nat.floor_le (timed_nn (d := d) hu b)]
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  have he : d b ≤ d i := le_of_not_gt fun e => hi' (mem_filter.mpr ⟨mem_univ _,e⟩)
  by_contra hn
  exact ((mem_filter.mp hi).2).not_ge (hmin i (mem_filter.mpr ⟨mem_univ _,he,.inr hn⟩))

end AH.Census.Group.Heat.Motion
