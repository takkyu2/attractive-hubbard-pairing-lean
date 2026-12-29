module

public import Pairing.GridMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Finite nonnegative majorants without a factor for the number of time slices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι κ τ : Type}

def Controls (A B : Matrix ι κ ℝ) : Prop := ∀ i j, |A i j| ≤ B i j

namespace Controls

variable {A B A' B' : Matrix ι κ ℝ}

theorem pos (h : Controls A B) (i j) : 0 ≤ B i j := (abs_nonneg _).trans (h i j)

theorem mono (h : Controls A B) {C : Matrix ι κ ℝ} (hc : ∀ i j, B i j ≤ C i j) :
    Controls A C := fun i j => (h i j).trans (hc i j)

theorem neg (h : Controls A B) : Controls (-A) B := by
  intro i j
  rw [Matrix.neg_apply,abs_neg]
  exact h i j

theorem scale (h : Controls A B) {s : ℝ} (hs : |s| ≤ 1) : Controls (s • A) B := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (h i j)

theorem add (h : Controls A B) (k : Controls A' B') : Controls (A + A') (B + B') :=
  fun i j => (abs_add_le ..).trans (add_le_add (h i j) (k i j))

theorem sub (h : Controls A B) (k : Controls A' B') : Controls (A - A') (B + B') := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul [Fintype κ] {C D : Matrix κ τ ℝ} (h : Controls A B) (k : Controls C D) :
    Controls (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h i l) (k l j) (abs_nonneg _) (h.pos i l)

theorem one [DecidableEq ι] : Controls (1 : SqR ι) 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem tr [Fintype ι] {C D : SqR ι} (h : Controls C D) :
    |C.trace| ≤ D.trace := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => h i i)

end Controls

variable [Fintype ι] [DecidableEq ι] {B W : SqR ι}

structure Resolves (B W : SqR ι) : Prop where
  pos : ∀ i j, 0 ≤ W i j
  more : ∀ i j, (1 + B*W) i j ≤ W i j

namespace Resolves

def mass (W : SqR ι) (i : ι) := ∑ j, W i j

theorem margin (h : Resolves B W) (i : ι) :
    1 + ∑ j, B i j * mass W j ≤ mass W i := by
  have he := sum_le_sum (s := univ) fun j _ => h.more i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true] at he
  rw [sum_comm] at he
  simpa only [mass,Finset.mul_sum] using he

theorem contract (h : Resolves B W) (hb : ∀ i j, 0 ≤ B i j)
    (v : ι → ℝ) (hv : ∀ i, v i ≤ ∑ j, B i j * v j) (l : ι) : v l ≤ 0 := by
  have hm (i) : 0 < mass W i := by
    have hn : 0 ≤ ∑ j, B i j * mass W j :=
      sum_nonneg fun j _ => mul_nonneg (hb i j) (sum_nonneg fun k _ => h.pos j k)
    linarith only [h.margin i,hn]
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => v i / mass W i) ⟨l,mem_univ _⟩
  by_contra! hl
  have hp := (div_pos hl (hm l)).trans_le (hi l (mem_univ l))
  let a := v i / mass W i
  have hh : v i ≤ (∑ j, B i j * mass W j)*a := by
    refine (hv i).trans ?_
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc,mul_comm (mass W j)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hm j)).mp (hi j (mem_univ _))) (hb i j)
  have he : mass W i * a = v i := by rw [mul_comm,div_mul_cancel₀ _ (hm i).ne']
  have ht := mul_le_mul_of_nonneg_right (h.margin i) hp.le
  change (1 + _) * a ≤ mass W i * a at ht
  linarith only [hh,he,ht,show 0 < a from hp]

end Resolves
end AH.Wick
