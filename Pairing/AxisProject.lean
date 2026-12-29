module

public import Pairing.AxisFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the list-dependent displacement offset under an arbitrary exterior law -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

theorem representative {ι : Type} (k : Ω → ι) (f : Ω → ℝ)
    (h : ∀ o w, prob μ o ≠ 0 → prob μ w ≠ 0 → k o = k w → |f o - f w| ≤ B) :
    ∃ v : ι → ℝ, ∀ o, prob μ o ≠ 0 → |f o - v (k o)| ≤ B := by
  let P := fun i => ∃ w, prob μ w ≠ 0 ∧ k w = i
  refine ⟨fun i => if hw : P i then f hw.choose else 0,fun o ho => ?_⟩
  have hp : P (k o) := ⟨o,ho,rfl⟩
  simp only [dite_eq_left hp]
  exact h _ _ ho hp.choose_spec.1 hp.choose_spec.2.symm

theorem Samples.lift_axis {N : ℕ} {s : E → ℤ} (h : L.Samples μ x Z) (hz : 0 < Z)
    (A : L.Axis N s) (hn : 0 < N) (R : ∀ o, L.I (x o).1 → ℤ)
    (hr : ∀ o, prob μ o ≠ 0 → A.short (x o) (R o))
    (W : Ω → ℝ)
    (he : ∀ o w, prob μ o ≠ 0 → prob μ w ≠ 0 → L.index (x o) = L.index (x w) →
      |W o - W w - (((∑ i, R o i : ℤ):ℝ)/N - ((∑ i, R w i : ℤ):ℝ)/N)| ≤ B) :
    ∃ v : L.Key → ℝ, ∀ o, prob μ o ≠ 0 →
      |W o - (v (L.index (x o)) + Assigned.toll s (L.current (x o)))| ≤ B := by
  let k := fun o => L.index (x o)
  let f := fun o => W o - (Assigned.toll s (L.current (x o)):ℝ)
  have hi (o w) (ho : prob μ o ≠ 0) (hw : prob μ w ≠ 0) (hk : k o = k w) :
      |f o - f w| ≤ B := by
    have hh := A.same hn hk (h.valid hz ho) (h.valid hz hw) (hr o ho) (hr w hw)
    unfold Axis.count at hh
    refine le_trans (le_of_eq (congrArg abs ?_)) (he o w ho hw hk)
    unfold f
    linarith only [hh]
  obtain ⟨v,hv⟩ := representative k f hi
  refine ⟨v,fun o ho => ?_⟩
  have ht := hv o ho
  rw [add_comm (v _),← sub_sub]
  exact ht

end Plan
end AH.Label
