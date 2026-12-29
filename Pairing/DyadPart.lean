module

public import Pairing.DyadPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Subadditivity of the running maximum on adjoining shells -/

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

omit [Fintype B]

theorem peak_cap {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ U ∈ 𝒮, ∀ i, |dev p u (U ∩ S) w i| ≤ a) : peak 𝒮 p u S w ≤ a := by
  apply max'_le
  intro b hb
  rcases mem_insert.mp hb with e|e
  · exact e.trans_le ha
  obtain ⟨⟨U,i⟩,hU,rfl⟩ := mem_image.mp e
  exact h U (mem_product.mp hU).1 i

theorem peak_empty : peak 𝒮 p u ∅ w = 0 :=
  le_antisymm (peak_cap le_rfl (by simp [dev,elapsed,lifted])) peak_nn

omit [Fintype I] in
theorem dev_partition (h : S ⊆ T) (i : I) :
    dev p u T w i = dev p u S w i + dev p u (T \ S) w i := by
  have hl : lifted T w i = lifted S w i + lifted (T \ S) w i := by
    rw [add_comm]
    exact (sum_sdiff h).symm
  have he : elapsed u T = elapsed u S + elapsed u (T \ S) := by
    rw [add_comm]
    exact (sum_sdiff h).symm
  simp only [dev,he,hl,Int.cast_add]; ring

theorem peak_partition (h : S ⊆ T) :
    peak 𝒮 p u T w ≤ peak 𝒮 p u S w + peak 𝒮 p u (T \ S) w := by
  apply peak_cap (add_nonneg peak_nn peak_nn)
  intro U hU i
  have he : (U ∩ T) \ (U ∩ S) = U ∩ (T \ S) := by
    ext; simp; tauto
  rw [dev_partition (inter_subset_inter (Subset.refl U) h),he]
  exact (abs_add_le ..).trans (add_le_add (peak_bound hU i) (peak_bound hU i))

end AH.Census.Group.Heat.Motion
