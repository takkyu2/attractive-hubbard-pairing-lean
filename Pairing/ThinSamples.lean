module

public import Pairing.FiberReserve
import Mathlib.Tactic.Positivity

/-! # Repeated times in independent sampling -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fiber

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] {A : ι → Ω → ℝ} {h : ℝ}

structure Diffuse (A : ι → Ω → ℝ) (h : ℝ) : Prop where
  nn : ∀ i s, 0 ≤ A i s
  sub : ∀ i, ∑ s, A i s ≤ 1
  cap : ∀ i s, A i s ≤ h

def draw (A : ι → Ω → ℝ) (x : ι → Ω) := ∏ i, A i (x i)
def hit (a b : ι) (s : Ω) (x : ι → Ω) :=
  if a ≠ b ∧ x a = s ∧ x b = s then draw A x else 0

theorem Diffuse.draw_nn (ha : Diffuse A h) (x) : 0 ≤ draw A x :=
  prod_nonneg fun _ _ => ha.nn ..

theorem Diffuse.total [DecidableEq ι] (ha : Diffuse A h) : ∑ x, draw A x ≤ 1 := by
  unfold draw
  rw [← Fintype.prod_sum]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => ha.nn ..) (fun _ _ => ha.sub _)

theorem Diffuse.hit_nn (ha : Diffuse A h) (a b : ι) (s : Ω) (x) :
    0 ≤ hit (A := A) a b s x := by unfold hit; split; exact ha.draw_nn _; exact le_rfl

theorem Diffuse.hit_bound [DecidableEq ι] (ha : Diffuse A h) (a b : ι) (s : Ω) :
    ∑ x, hit (A := A) a b s x ≤ A a s * h := by
  by_cases e : a = b
  · simp only [hit,e,ne_eq,not_true_eq_false,false_and,ite_false,sum_const_zero]
    exact mul_nonneg (ha.nn ..) ((ha.nn a s).trans (ha.cap a s))
  let f (i : ι) (t : Ω) := if (i = a ∨ i = b) ∧ t ≠ s then 0 else A i t
  have he (x : ι → Ω) : hit (A := A) a b s x = ∏ i, f i (x i) := by
    unfold hit
    split
    · rename_i hx
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = a ∨ i = b
      · rcases hi with rfl|rfl <;> simp [f,hx.2.1,hx.2.2]
      simp [f,hi]
    rename_i hx
    symm
    by_cases hh : x a = s
    · have hh' : x b ≠ s := fun h => hx ⟨e,hh,h⟩
      exact prod_eq_zero (mem_univ b) (by simp [f,hh'])
    exact prod_eq_zero (mem_univ a) (by simp [f,hh])
  have hl (i : ι) : ∑ t, f i t ≤ 1 := by
    refine le_trans (sum_le_sum fun t _ => ?_) (ha.sub i)
    unfold f; split; exact ha.nn ..; exact le_rfl
  have hf (i : ι) : 0 ≤ ∑ t, f i t := by
    apply sum_nonneg; intro t _; unfold f; split; exact le_rfl; exact ha.nn ..
  have hg (i : ι) (hi : i = a ∨ i = b) : ∑ t, f i t = A i s := by
    simp [f,hi,ite_not]
  simp_rw [he]
  rw [← Fintype.prod_sum,← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm e,mem_univ b⟩),
    hg a (.inl rfl),hg b (.inr rfl)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (ha.nn ..) (prod_le_one₀ (fun i _ => hf i) (fun i _ => hl i))).trans
      (ha.cap b s)) (ha.nn ..)
end AH.Fiber
