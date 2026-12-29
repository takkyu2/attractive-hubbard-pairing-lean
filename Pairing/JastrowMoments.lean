module

public import Pairing.Jastrow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Occupation moments in the trial vector -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Jastrow

variable {X : Type} [Fintype X]

def mark (x : X) (a : Bits X) : ℝ := if a x then 1 else 0
def E (v : Ket X) (g : Bits X → ℝ) := ∑ s, g s.1 * (v s ())^2

omit [Fintype X] in
theorem mark_nn (x : X) (a : Bits X) : 0 ≤ mark x a := by unfold mark; split <;> norm_num
omit [Fintype X] in
theorem mark_sq (x : X) (a : Bits X) : mark x a ^ 2 = mark x a := by
  unfold mark; split <;> norm_num

variable (v : Ket X)

theorem E_mono {g h : Bits X → ℝ} (e : ∀ a, g a ≤ h a) :
    E v g ≤ E v h :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (e s.1) (sq_nonneg _)

theorem E_mul (r : ℝ) (g : Bits X → ℝ) : E v (fun a => r * g a) = r * E v g := by
  simp only [E,mul_assoc,Finset.mul_sum]

theorem E_sum {α : Type} (D : Finset α) (g : α → Bits X → ℝ) :
    E v (fun a => ∑ x ∈ D, g x a) = ∑ x ∈ D, E v (g x) := by
  simp only [E,Finset.sum_mul]; rw [sum_comm]

theorem E_const (r : ℝ) : E v (fun _ => r) = r * mass v := by
  rw [E,mass_sum,Finset.mul_sum]

theorem E_num (x : X) : E v (mark x) = bracket v (num false x) := by
  rw [bracket,Matrix.mul_assoc,num_diag]
  simp only [trace,diag_apply,Fintype.sum_unique,Matrix.mul_apply,transpose_apply,E,
    Bool.false_eq_true,↓reduceIte,mark]
  simp only [diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem E_nums (x y : X) :
    E v (fun a => mark x a * mark y a) = bracket v (num false x * num false y) := by
  rw [bracket,Matrix.mul_assoc,num_diag,num_diag,diagonal_mul_diagonal]
  simp only [trace,diag_apply,Fintype.sum_unique,Matrix.mul_apply,transpose_apply,E,
    Bool.false_eq_true,↓reduceIte,mark]
  simp only [diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem E_pair (hv : Paired v) (x : X) : E v (mark x) = bracket v (pair x x) := by
  rw [E_num]; exact bracket_congr _ (hv.num_eq_pair ..)

theorem E_both (hv : Paired v) (x y : X) :
    E v (fun a => mark x a * mark y a) = bracket v (countBoth x y) := by
  rw [E_nums]
  apply bracket_congr
  rw [countBoth,Matrix.mul_assoc,hv.num_eq_pair false y,← Matrix.mul_assoc,
    (num_pair_comm ..).eq,Matrix.mul_assoc,hv.num_eq_pair,← Matrix.mul_assoc,(pair_comm ..).eq]

theorem E_shift (hv : Paired v) {x y : X} (h : x ≠ y) :
    E v (fun a => mark x a * mark y a) = E (b x * v) (mark y) := by
  have e : bracket v (countBoth x y) = bracket v (pair x x * num false y) := by
    apply bracket_congr
    rw [countBoth,Matrix.mul_assoc,Matrix.mul_assoc (pair x x) (num false y),hv.num_eq_pair]
  rw [E_both v hv,e,E_num,bracket,bracket,transpose_mul,pair]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (num false y) (b x),(num_b_ne false h.symm).eq,Matrix.mul_assoc]

variable {f : X → X → ℝ} (r : ℝ) (hf : Profile f)
local notation "u" => vector f r
include hf

theorem single_eq (x : X) :
    E u (mark x) = r^2 * E u (fun a => field f x a ^ 4) := by
  rw [E_pair _ (paired f r),pair,← mass_mul,mass_sum,E,Finset.mul_sum]
  exact sum_congr rfl fun s _ => by rw [remove r hf]; ring

theorem single_cap (x : X) : E u (mark x) ≤ r^2 * mass u := by
  rw [single_eq r hf]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h (a : Bits X) : field f x a ^ 4 ≤ 1 := pow_le_one₀ (field_nn hf ..) (field_le hf ..)
  simpa only [E_const,one_mul] using E_mono u h

theorem joint_cap {x y : X} (h : x ≠ y) :
    E u (fun a => mark x a * mark y a) ≤ (r^2)^2 * f x y ^ 4 * mass u := by
  have hp : E u (fun a => mark x a * mark y a) ≤
      (r^2 * f x y ^ 4) * E u (mark y) := by
    rw [E_shift _ (paired f r) h,E,E,Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [remove r hf]
    by_cases hy : s.1 y = true
    · rw [mark,ite_eq_left hy,one_mul,one_mul]
      calc
        _ = r^2 * field f x s.1 ^ 4 * (u s ())^2 := by ring
        _ ≤ _ := by
          have hn := field_nn hf x s.1
          gcongr
          exact field_le_factor hf x s.1 y hy
    simp [mark,hy]
  exact hp.trans ((mul_le_mul_of_nonneg_left (single_cap r hf y)
    (by positivity : 0 ≤ r^2 * f x y ^ 4)).trans_eq (by ring))

theorem both_cap {x y : X} (h : x ≠ y) :
    bracket u (countBoth x y) ≤ (r^2)^2 * f x y ^ 4 * mass u := by
  rw [← E_both _ (paired f r)]; exact joint_cap r hf h

end AH.Jastrow
