module

public import Pairing.RollGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A conflict can only decrease the local normalizing factor -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}

namespace Graph
variable (G : Graph I A Ω E) [Fintype E]
    (l) (i : I) (t : I → A → Ω) (x : A → Ω)
local notation "F₀" => G.score l
local notation "K₀" => G.outer i l t
local notation "u₀" => update t i x
local notation "P₀" => G.pinned i

omit [Fintype I] [Fintype A] [Fintype Ω]
omit [Fintype E] in
theorem away_value (e : E) (h : ¬G.incident i e) :
    G.value l (take l u₀) e = G.value l (take l t) e := by
  rw [incident,not_or] at h
  simp only [value,take,update_of_ne h.1,update_of_ne h.2]

omit [Fintype E] in
theorem independent {j : I} (h : ∀ e, G.incident j e → ¬G.incident i e) :
    G.pinned j u₀ ↔ G.pinned j t := by
  refine exists_congr fun e => and_congr_right fun he => ?_
  have hv := h e he
  rw [incident,not_or] at hv
  simp only [marked,clashes,update_of_ne hv.1,update_of_ne hv.2]

theorem score_nn : 0 ≤ F₀ t :=
  prod_nonneg fun _ _ => (G.range ..).1

theorem outer_nn : 0 ≤ K₀ :=
  prod_nonneg fun _ _ => (G.range ..).1

theorem score_le : F₀ u₀ ≤ K₀ := by
  have he : G.outer i l u₀ = K₀ :=
    prod_congr rfl fun e he => G.away_value l i t x e (mem_filter.mp he).2
  rw [← he,score,factor,outer]
  rw [← prod_filter_mul_prod_filter_not univ (fun e => ¬G.incident i e)]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => (G.range ..).1)
    (prod_le_one₀ (fun _ _ => (G.range ..).1) (fun _ _ => (G.range ..).2))

theorem score_free (h : ¬P₀ u₀) : F₀ u₀ = K₀ := by
  rw [score,factor,outer]
  refine Eq.trans (prod_subset (filter_subset _ _) ?_).symm
    (prod_congr rfl fun e he => G.away_value l i t x e (mem_filter.mp he).2)
  intro e he hn
  exact not_ne_iff.mp fun hv => h ⟨e,Classical.byContradiction fun h' =>
    hn (mem_filter.mpr ⟨he,h'⟩),G.mark_of_value l _ hv⟩

end Graph
end AH.Roll
