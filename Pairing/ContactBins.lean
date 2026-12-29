module

public import Pairing.MotionOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Sampling a half-open time interval by the left edges of unequal bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

open Stopping
variable {B : Type} [Fintype B] {u : B → ℝ} {d : B → ℕ} {a c : ℝ}
local notation "Θ" => ∑ b, u b

omit [Fintype B] in
theorem elapsed_mono (hu : ∀ b, 0 ≤ u b) {S T : Finset B} (h : S ⊆ T) :
    elapsed u S ≤ elapsed u T := sum_le_sum_of_subset_of_nonneg h fun b _ _ => hu b

theorem elapsed_le (hu : ∀ b, 0 ≤ u b) (S : Finset B) : elapsed u S ≤ Θ :=
  elapsed_mono hu (subset_univ _)

def timed (d : B → ℕ) (u : B → ℝ) (b : B) := elapsed u (before d (d b))

def period (d : B → ℕ) (u : B → ℝ) (a c : ℝ) :=
  univ.filter fun b => a ≤ timed d u b ∧ timed d u b < c

theorem next_cut (hd : Function.Injective d) (hm : ∀ b, u b ≤ 1)
    (ha : 0 < a) (ht : a ≤ Θ) :
    ∃ k, a ≤ elapsed u (before d k) ∧ elapsed u (before d k) ≤ a+1 ∧
      ∀ j < k, elapsed u (before d j) < a := by
  have hit : ∃ k, a ≤ elapsed u (before d k) := by
    have he : before d (univ.sup d + 1) = univ := by
      ext b
      exact mem_filter.trans ⟨fun h => h.1,fun h => ⟨h,Nat.lt_succ_of_le (le_sup h)⟩⟩
    exact ⟨_,by rw [he]; exact ht⟩
  have h := Nat.find_spec hit
  have hn : Nat.find hit ≠ 0 := by
    intro e
    rw [e] at h
    simp [elapsed,before] at h
    exact ha.not_ge h
  let k := Nat.find hit - 1
  have hk : Nat.find hit = k+1 := by unfold k; omega
  have he := not_le.mp (Nat.find_min hit (show k < Nat.find hit by omega))
  refine ⟨_,h,?_,fun _ hj => not_le.mp (Nat.find_min hit hj)⟩
  rw [hk]
  by_cases h' : ∃ b, d b = k
  · obtain ⟨b,hb⟩ := h'
    have e : before d (k+1) = insert b (before d k) := by
      rw [← hb]
      ext t
      simp [before,le_iff_eq_or_lt,hd.eq_iff]
    rw [e,elapsed,sum_insert (by simp [before,hb]),add_comm (u b)]
    exact add_le_add he.le (hm b)
  have e : before d (k+1) = before d k := by
    ext b
    have hn' : d b ≠ k := fun e => h' ⟨_,e⟩
    simp only [before,mem_filter,mem_univ,true_and]
    omega
  rw [e]
  linarith only [he]

theorem period_length (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (hm : ∀ b, u b ≤ 1)
    (ha : 0 < a) (hc : a < c) (ht : c ≤ Θ) :
    c-a-1 ≤ ∑ b ∈ period d u a c, u b := by
  obtain ⟨k,hk,hk',_⟩ := next_cut hd hm ha (hc.le.trans ht)
  obtain ⟨l,hl,_,hl'⟩ := next_cut hd hm (ha.trans hc) ht
  have h : before d l ⊆ before d k ∪ period d u a c := by
    intro b hb
    by_cases he : d b < k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      hk.trans (elapsed_mono hu (before_le d (le_of_not_gt he))),hl' _ (mem_filter.mp hb).2⟩)
  have he := hl.trans (elapsed_mono hu h)
  have hh : elapsed u (before d k ∪ period d u a c) +
      elapsed u (before d k ∩ period d u a c) =
      elapsed u (before d k) + elapsed u (period d u a c) := sum_union_inter
  have hn : 0 ≤ elapsed u (before d k ∩ period d u a c) :=
    sum_nonneg fun _ _ => hu _
  change c-a-1 ≤ elapsed u (period d u a c)
  linarith only [he,hh,hn,hk']

end AH.Census.Group.Heat.Motion
