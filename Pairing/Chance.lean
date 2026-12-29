module

public import Pairing.SectorTrial
import Mathlib.Tactic.Positivity

/-! # Probabilities of a finite union of clock events -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group

variable {Ω D : Type} [Fintype Ω] {w : Ω → ℝ} {P Q : Ω → Prop}

def chance (w : Ω → ℝ) (P : Ω → Prop) := ∑ Y, if P Y then w Y else 0

theorem chance_mono (hw : ∀ Y, 0 ≤ w Y) (h : ∀ Y, P Y → Q Y) :
    chance w P ≤ chance w Q := by
  apply sum_le_sum
  intro Y _
  by_cases hp : P Y
  · simp [hp,h Y hp]
  simp only [hp,ite_false]; split <;> first | exact hw Y | exact le_rfl

theorem chance_nn (hw : ∀ Y, 0 ≤ w Y) (P : Ω → Prop) : 0 ≤ chance w P :=
  sum_nonneg fun Y _ => by split <;> first | exact hw Y | exact le_rfl

theorem chance_or (hw : ∀ Y, 0 ≤ w Y) (P Q : Ω → Prop) :
    chance w (fun Y => P Y ∨ Q Y) ≤ chance w P + chance w Q := by
  rw [chance,chance,chance,← sum_add_distrib]
  apply sum_le_sum
  intro Y _
  by_cases hp : P Y <;> by_cases hq : Q Y <;> simp [hp,hq,hw]

theorem chance_union (hw : ∀ Y, 0 ≤ w Y) (G : D → Ω → Prop) (T : Finset D) :
    chance w (fun Y => ∃ d ∈ T, G d Y) ≤ ∑ d ∈ T, chance w (G d) := by
  unfold chance
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro Y _
  have h (d : D) (_ : d ∈ T) : 0 ≤ if G d Y then w Y else 0 := by
    split <;> first | exact hw Y | exact le_rfl
  split
  · rename_i he
    obtain ⟨d,hd,hg⟩ := he
    simpa only [ite_eq_left hg] using single_le_sum h hd
  exact sum_nonneg h

theorem chance_charge (P : Ω → Prop) (r : ℝ) :
    (∑ Y, (if P Y then r else 0)^2 * w Y) = r^2 * chance w P := by
  simp only [chance,Finset.mul_sum]
  exact sum_congr rfl fun Y _ => by split <;> simp

end AH.Census.Group
