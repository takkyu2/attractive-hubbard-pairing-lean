module

public import Pairing.ScaledLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Second order on neutral intervals and a separate price for changed ones -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {α : Type} [Fintype α] [DecidableEq α]
  (X Y S : Finset α) (K : SqR α) (w : α → ℝ) (r p : ℝ)

def removed (X Y S : Finset α) (w : α → ℝ) (r : ℝ) :=
  ∑ j, if j ∈ S then 0 else mass X Y r w j

def neutral := Rows.prune (K * diagonal w) S

theorem neutral_le (h : ∀ i ∈ S, ∀ j ∈ S, |K i j| ≤ 1) (i j : α) :
    |neutral S K w i j| ≤ |w j| := by
  rw [neutral,Rows.prune_entry]
  split
  · rename_i e
    rw [Matrix.mul_diagonal,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _ e.1 _ e.2)
  simp

theorem neutral_rows (hr : 1 ≤ r) (hp : 0 ≤ p) (hm : 2*(r*p) ≤ 1)
    (h : ∀ i ∈ S, ∀ j ∈ S, |K i j| ≤ 1)
    (ht : ∀ i, ∑ j ∈ reachable K i, mass X Y r w j ≤ p) :
    Rows ((neutral S K w).map abs) (fun _ => 1) (fun j => |w j|) p := by
  refine ⟨fun _ _ => abs_nonneg _,fun _ => one_pos,fun _ => abs_nonneg _,hp,
    by linarith only [hm,le_mul_of_one_le_left hp hr],?_,?_⟩
  · intro i
    simp only [Matrix.map_apply,mul_one]
    refine le_trans ?_ (ht i)
    rw [reachable,sum_filter]
    refine sum_le_sum fun j _ => ?_
    split
    · exact (neutral_le S K w h i j).trans (mass_ge X Y w r hr j)
    rename_i hj
    rw [neutral,Rows.prune_entry,Matrix.mul_diagonal,not_not.mp hj,zero_mul,ite_self,abs_zero]
  intro i j
  rw [one_mul]
  exact neutral_le S K w h i j

theorem separated_log (hr : 1 ≤ r) (hp : 0 ≤ p) (hm : 2*(r*p) ≤ 1)
    (hk : ∀ i j, |K i j| ≤ if i ∈ X ∧ j ∈ Y then r^2 else 1)
    (h : ∀ i ∈ S, ∀ j ∈ S, |K i j| ≤ 1)
    (ht : ∀ i, ∑ j ∈ reachable K i, mass X Y r w j ≤ p) :
    (1 + K * diagonal w).det ≠ 0 ∧
    |Real.log (1+K * diagonal w).det - (neutral S K w).trace +
      (neutral S K w * neutral S K w).trace / 2| ≤
      2*r*removed X Y S w r + 2*p^2 * ∑ j, |w j| := by
  have hs := scaled_rows X Y K w r p hr hp hm hk ht
  have hn := neutral_rows X Y S K w r p hr hp hm h ht
  have hc : Controls (K * diagonal w) ((K * diagonal w).map abs) := fun _ _ => le_rfl
  refine ⟨hs.nonsingular hc,?_⟩
  have he := Rows.normal_part S hs hc hn (fun _ _ => le_rfl)
  refine he.trans_eq ?_
  rw [removed,mul_assoc 2 r]
  congr 2
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by
    split
    · simp
    have h0 := (zero_lt_one.trans_le (factor_ge X r hr j)).ne'
    field_simp

end AH.Wick.Clock
