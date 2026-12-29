module

public import Pairing.Wire
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growing an open graph inside an arbitrary signed history sum -/

@[expose] public section
noncomputable section
open Classical Finset

namespace AH.Wire
variable {E V Ω : Type} [Fintype Ω] (g : Network E V)

structure Valid (R F : Finset E) : Prop where
  incoming : Set.InjOn g.dst F
  outgoing : Set.InjOn g.src F
  follow : ∀ i ∈ F, ∃ j ∈ F, g.src j = g.dst i ∧ (j ∈ R ∨ j ∈ g.next i)

variable (s : Ω → Finset E) (f : Ω → ℝ)

def partialSum (F : Finset E) : ℝ := ∑ ω, if F ⊆ s ω then f ω else 0

theorem witness {F : Finset E} (h : partialSum s f F ≠ 0) :
    ∃ ω, f ω ≠ 0 ∧ F ⊆ s ω := by
  by_contra! he
  apply h
  apply sum_eq_zero
  intro ω _
  split
  · exact not_ne_iff.mp fun k => he ω k (by assumption)
  rfl

theorem initial {R : Finset E} (h : ∀ ω, f ω ≠ 0 → R ⊆ s ω) :
    partialSum s f R = ∑ ω, f ω := by
  apply sum_congr rfl
  intro ω _
  by_cases he : f ω = 0
  · simp [he]
  exact ite_eq_left (h ω he)

variable (R : Finset E) (hs : ∀ ω, f ω ≠ 0 → Valid g R (s ω))
include hs

theorem partial_inj {F : Finset E} (h : partialSum s f F ≠ 0) : Set.InjOn g.dst F := by
  obtain ⟨ω,hω,hf⟩ := witness s f h
  exact (hs ω hω).incoming.mono hf

theorem partial_step {F : Finset E} {i : E} (hr : R ⊆ F) (hi : i ∈ tips g F) :
    partialSum s f F = ∑ j ∈ g.next i, partialSum s f (insert j F) := by
  unfold partialSum
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases he : f ω = 0
  · simp [he]
  by_cases hf : F ⊆ s ω
  · rw [ite_eq_left hf]
    obtain ⟨j,hj',hl,hjr⟩ := (hs ω he).follow i (hf ((tip g).mp hi).1)
    have hj := hjr.resolve_left (fun he' => ((tip g).mp hi).2 _ (hr he') hl)
    rw [sum_eq_single_of_mem j hj,ite_eq_left (insert_subset hj' hf)]
    intro k hk hne
    apply ite_eq_right
    intro h
    exact hne ((hs ω he).outgoing (h (mem_insert_self ..)) hj'
      ((g.link i k hk).trans (g.link i j hj).symm))
  simp [insert_subset_iff,hf]

variable [Fintype E] (c d : E → ℝ) (p : V → ℝ) (Z : ℝ)
  (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 1 ≤ d i) (hz : 0 ≤ Z)
  (start : ∀ ω, f ω ≠ 0 → R ⊆ s ω)
  (step : ∀ i, (∑ j ∈ g.next i, tilt g c p j * d j) ≤ d i)
  (closed : ∀ F, R ⊆ F → tips g F = ∅ → ∀ ω, f ω ≠ 0 → F ⊆ s ω →
    |partialSum s f F| ≤ Z * ∏ i ∈ F, c i)
include hc hd hz start step closed

theorem signed_bound : |∑ ω, f ω| ≤ Z * (∏ i ∈ R, tilt g c p i) * ∏ i ∈ R, d i := by
  have he (F : Finset E) (hf : R ⊆ F) (hh : tips g F = ∅) :
      |partialSum s f F| ≤ Z * ∏ i ∈ F, c i := by
    by_cases hn : partialSum s f F = 0
    · rw [hn,abs_zero]; exact mul_nonneg hz (prod_nonneg fun _ _ => hc _)
    obtain ⟨ω,hω,hw⟩ := witness s f hn
    exact closed _ hf hh _ hω hw
  rw [← initial s f start]
  apply (estimate g c d p Z hc hd hz step R (partialSum s f)
    (fun _ _ => partial_inj g s f R hs) (fun _ hr _ => partial_step g s f R hs hr) he R (Subset.refl _)).trans
  apply mul_le_mul_of_nonneg_left
  · exact extend_prod d hd (fun _ hi => ((tip g).mp hi).1)
  exact mul_nonneg hz (prod_nonneg fun i _ => mul_nonneg (hc _) (Real.exp_pos _).le)

end AH.Wire
