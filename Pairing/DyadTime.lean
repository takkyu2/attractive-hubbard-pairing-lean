module

public import Pairing.DyadPart
public import Pairing.ContactBins
import Mathlib.Tactic.Linarith

/-! # Time and displacement on a fixed real observation window -/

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
open Stopping

variable {a c : ℝ}

theorem period_upper (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (hm : ∀ b, u b ≤ 1) (hc : a ≤ c) :
    elapsed u (period d u a c) ≤ c-a+1 := by
  let P := period d u a c
  by_cases he : P.Nonempty
  · obtain ⟨i,hi,h₁⟩ := exists_min_image P d he
    obtain ⟨j,hj,h₂⟩ := exists_max_image P d he
    have h₃ : Disjoint (before d (d i)) P :=
      disjoint_left.mpr fun b hb hb' => ((mem_filter.mp hb).2).not_ge (h₁ b hb')
    have h₄ : before d (d i) ∪ P ⊆ insert j (before d (d j)) := by
      intro b hb
      have h : d b ≤ d j := by
        rcases mem_union.mp hb with h|h
        · exact ((mem_filter.mp h).2).le.trans (h₁ j hj)
        exact h₂ b h
      rcases h.eq_or_lt with e|e
      · exact mem_insert.mpr (.inl (hd e))
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩)
    have he' := elapsed_mono hu h₄
    rw [elapsed,sum_union h₃,elapsed,sum_insert (by simp [before])] at he'
    change timed d u i + elapsed u P ≤ u j + timed d u j at he'
    change elapsed u P ≤ _
    linarith only [he',hm j,(mem_filter.mp hi).2.1,(mem_filter.mp hj).2.2]
  change elapsed u P ≤ _
  rw [not_nonempty_iff_eq_empty.mp he,elapsed,sum_empty]
  linarith only [hc]

theorem period_sub (hu : ∀ b, 0 ≤ u b) (hs : S ∈ cuts d) (ht : T ∈ cuts d)
    (ha : a ≤ elapsed u S) (hc : elapsed u T < c) : T \ S ⊆ period d u a c := by
  obtain ⟨_,k,rfl⟩ := mem_filter.mp hs
  obtain ⟨_,l,rfl⟩ := mem_filter.mp ht
  intro b hb
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hb
  have hk : k ≤ d b := le_of_not_gt fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,ha.trans (elapsed_mono hu (before_le d hk)),
    (elapsed_mono hu (before_le d ((mem_filter.mp ht).2).le)).trans_lt hc⟩

omit [Fintype B] in
theorem dev_interval (h : S ⊆ T) (hs : S ∈ 𝒮) (ht : T ∈ 𝒮) (hu : T \ S ⊆ U)
    (i : I) : |dev p u (T \ S) w i| ≤ 2 * peak 𝒮 p u U w := by
  have he : (T ∩ U) \ (S ∩ U) = T \ S := by
    ext b
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun a => ⟨a.1.1,fun e => a.2 ⟨e,a.1.2⟩⟩,
      fun a => ⟨⟨a.1,hu (mem_sdiff.mpr a)⟩,fun e => a.2 e.1⟩⟩
  have e := dev_partition (p := p) (u := u) (w := w)
    (inter_subset_inter h (Subset.refl U)) i
  rw [he] at e
  rw [show dev p u (T \ S) w i = dev p u (T ∩ U) w i - dev p u (S ∩ U) w i by linarith only [e],two_mul]
  exact (abs_sub ..).trans (add_le_add (peak_bound ht i) (peak_bound hs i))

end AH.Census.Group.Heat.Motion
