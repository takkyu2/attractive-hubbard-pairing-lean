module

public import Pairing.RiskCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform expected reward for an exploration with large exogenous witnesses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

variable {A : Law n} {P : Stream n} {B : ℝ}

theorem deficit (T : Trial P B) (ha : Survival A) (k j : ℕ) :
    walk (expanded A) j (fun H => completion n k j (H j)) -
      walk (expanded A) j (fun H => reserve T.weight B k j (H j)) ≤ 2*overhead j := by
  induction k generalizing j with
  | zero =>
    have he : completion n 0 j = reserve T.weight B 0 j := by
      funext X
      by_cases h : X = ∅ <;> simp [completion,reserve,bit,h]
    rw [he,sub_self]
    exact mul_nonneg (by norm_num) (oh_pos _).le
  | succ k ih =>
    have hi := ih (j+1)
    rw [walk_next,walk_next] at hi
    simp only [extend_new] at hi
    simp only [completion,reserve,Mean.sub]
    change walk (expanded A) j (fun H => nextMask j (H j) (completion n k (j+1))) -
      walk (expanded A) j (fun H => nextMask j (H j) (reserve T.weight B k (j+1))) ≤ _ at hi
    linarith [average_charge T ha j,oh_split j,oh_pos (j+1)]

theorem gain_bound (T : Trial P B) (ha : Survival A) :
    5/8 ≤ A (gain T (level n)) := by
  have ht := deficit T ha (level n) 0
  rw [walk_zero,walk_zero] at ht
  have hl := (risk_left ha (level n)).trans (final_price n)
  have hg : expanded A (reserve T.weight B (level n) 0) - 1/8 ≤ A (gain T (level n)) := by
    let E := roll (univ : Finset (Site n)).toList
    have h := A.mono (f:=fun X => E (fun F => reserve T.weight B (level n) 0 (X ∪ F)) - 1/8)
      (g:=gain T (level n)) (fun _ => le_max_right ..)
    rw [A.sub,A.const] at h
    exact h
  change A (success (level n)) - expanded A (reserve T.weight B (level n) 0) ≤ 2*overhead 0 at ht
  norm_num [overhead] at ht
  linarith

theorem Scheme.site (hs : Scheme μ D) (x : Site n) :
    (μ.map D.sites) (fun X => bit (x ∈ X)) ≤ 1/16 := by
  refine le_trans ?_ ((hs.survival 0 x).trans ?_)
  · rw [walk_zero]
    change μ (fun o => bit (x ∈ D.sites o)) ≤ μ (fun o =>
      roll (univ : Finset (Site n)).toList (fun F => bit (x ∈ D.sites o ∪ F)))
    refine μ.mono fun o => ?_
    refine le_trans ((Mean.const (roll (univ : Finset (Site n)).toList) _).symm.le) ?_
    exact Mean.mono _ (fun F => bit_mono (fun h => mem_union_left _ h))
  rw [price,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((show (16:ℝ) ≤ 2^4 by norm_num).trans
    (pow_two_bound (by omega)))

theorem Scheme.gain (hs : Scheme μ D) (T : Trial P B) : 1/2 ≤ μ (fun o => prize T (D.sites o)) := by
  let A := μ.map D.sites
  change 1/2 ≤ A (prize T)
  have h := A.mono (f:=fun X => QXY.Dipole.gain T (level n) X - bit (0 ∈ X) - bit (T.point ∈ X))
    (g:=prize T) (fun X => by
      have h := (gain_range T (level n) X).2
      rw [prize]
      split
      · next he =>
          rcases he with h₁|h₂
          · rw [bit_true h₁]
            linarith [bit_nn (T.point ∈ X)]
          rw [bit_true h₂]
          linarith [bit_nn ((0:Site n) ∈ X)]
      linarith [bit_nn (T.point ∈ X),bit_nn ((0:Site n) ∈ X)])
  rw [A.sub,A.sub] at h
  linarith [gain_bound T hs.survival,hs.site 0,hs.site T.point]

end AH.Risk
