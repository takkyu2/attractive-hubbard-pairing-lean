module

public import Pairing.Copier
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # A graded product rule in cyclic time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wick
open GibbsTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def ordered (T : Fin n → SqR ι) := (List.ofFn T).prod

def before (e : Fin n → ℝ) (i : Fin n) := ∏ j, if j < i then e j else 1

def replace (T : Fin n → SqR ι) (i : Fin n) (X : SqR ι) :=
  ordered (fun j => if j = i then X else T j)

theorem replace_zero (T : Fin n → SqR ι) (i : Fin n) : replace T i 0 = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [replace,ordered,List.ofFn_succ]
    simp only [replace,ordered,List.ofFn_succ,List.prod_cons,(Fin.succ_ne_zero j).symm,
      ↓reduceIte,Fin.succ_inj]
    exact (congrArg ((T 0) * ·) (ih (fun k => T k.succ) j)).trans (mul_zero _)

theorem ordered_kron (A B : Fin n → SqR ι) :
    ordered (fun i => A i ⊗ₖ B i) = ordered A ⊗ₖ ordered B := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    simp only [ordered,List.ofFn_succ,List.prod_cons]
    rw [mul_kronecker_mul]
    exact congrArg ((A 0 ⊗ₖ B 0) * ·) (ih (fun i => A i.succ) (fun i => B i.succ))

theorem telescope (J : SqR ι) (T : Fin n → SqR ι) (e : Fin n → ℝ) :
    J * ordered T - (∏ j, e j) • (ordered T * J) =
      ∑ i, before e i • replace T i (J*T i - e i • (T i*J)) := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let U (j : Fin n) := T j.succ
    let g (j : Fin n) := e j.succ
    have he : ordered T = T 0 * ordered U := by simp only [ordered,List.ofFn_succ,List.prod_cons,U]
    have h₀ (B : SqR ι) : replace T 0 B = B * ordered U := by
      simp [replace,ordered,List.ofFn_succ,U]
    have h₁ (i : Fin n) (B : SqR ι) :
        replace T i.succ B = T 0 * replace U i B := by
      simp [replace,ordered,List.ofFn_succ,U,(Fin.succ_ne_zero i).symm]
    have hg (i : Fin n) : before e i.succ = e 0 * before g i := by
      rw [before,Fin.prod_univ_succ]
      simp [before,g]
    have hb : before e 0 = 1 := by simp [before]
    rw [he,Fin.prod_univ_succ,Fin.sum_univ_succ,hb,one_smul,h₀]
    have h₂ (i : Fin n) (B : SqR ι) : before e i.succ • replace T i.succ B =
        e 0 • (T 0 * (before g i • replace U i B)) := by
      rw [hg,h₁,mul_smul,Matrix.mul_smul]
    simp_rw [h₂]
    rw [← Finset.smul_sum,← Finset.mul_sum]
    change _ = _ + e 0 • (T 0 * (∑ i, before g i • replace U i (J*U i - g i • (U i*J))))
    rw [← ih U g]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      mul_smul,smul_sub,mul_assoc,g]
    abel

theorem cycle_rule (J : SqR ι) (T : Fin n → SqR ι) (e : Fin n → ℝ)
    (h : (∏ j, e j) = 1) :
    ∑ i, before e i * (replace T i (J*T i - e i • (T i*J))).trace = 0 := by
  have he := congrArg Matrix.trace (telescope J T e)
  rw [h,one_smul,trace_sub,trace_mul_comm,sub_self,trace_sum] at he
  simpa only [trace_smul,smul_eq_mul] using he.symm

end AH.Wick
