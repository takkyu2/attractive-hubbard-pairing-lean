module

public import Pairing.Sweep
import Mathlib.Tactic.Ring

/-! # Concatenation of the rank-one gates, with both trace and derivative -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick

structure Row (X : Type) where
  x : X
  y : X
  a : ℝ
  b : ℝ
  c : ℝ

variable {X : Type} [Fintype X] {n m : ℕ}

def Row.action (r : ℝ) (D : Row X) : Single X :=
  gate D.x D.y D.a (D.b+r*D.c)

def run (R : Fin n → Row X) (r : ℝ) := ordered (fun i => (R i).action r)

def K (R : Fin n → Row X) := bareMatrix (Row.x ∘ R) (Row.y ∘ R)

def A (R : Fin n → Row X) := pencil (K R) (Row.a ∘ R) (Row.b ∘ R)

def value (R : Fin n → Row X) := dimension X * (A R).det

def derivative (R : Fin n → Row X) :=
  dimension X * ((A R).adjugate * (diagonal (Row.c ∘ R) * K R)).trace

theorem run_eq (R : Fin n → Row X) (r : ℝ) :
    (run R r).trace = dimension X *
      (pencil (K R) (Row.a ∘ R) (fun k => (R k).b+r*(R k).c)).det :=
  gate_det (Row.x ∘ R) (Row.y ∘ R) _ _

theorem value_eq (R : Fin n → Row X) : (run R 0).trace = value R := by
  rw [run_eq]
  simp only [zero_mul,add_zero]
  rfl

theorem velocity (R : Fin n → Row X) :
    HasDerivAt (fun r => (run R r).trace) (derivative R) 0 := by
  let b (r : ℝ) (i : Fin n) := (R i).b+r*(R i).c
  have hw : ∀ i, HasDerivAt (fun r => b r i) ((Row.c ∘ R) i) 0 := by
    intro i
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (R i).c).const_add (R i).b)
  simp_rw [run_eq]
  have h := (pencil_diff (K R) (Row.a ∘ R) hw).det.const_mul (dimension X)
  simpa only [b,zero_mul,add_zero] using! h

def flatten (D : Fin n → Fin m → Row X) (i : Fin (n*m)) :=
  let p := finProdFinEquiv.symm i
  D p.1 p.2

theorem concatenate (D : Fin n → Fin m → Row X) (r : ℝ) :
    run (flatten D) r = ordered (fun i => run (D i) r) := by
  rw [run,ordered,List.ofFn_mul,List.prod_flatten,List.map_ofFn,ordered]
  congr 2
  funext i
  simp only [Function.comp_apply,run,ordered]
  congr 2
  funext j
  have ef (a : Fin (n*m)) (e : a.val = j.val + m*i.val) :
      flatten D a = D i j := by
    rw [show a = finProdFinEquiv (i,j) by apply Fin.ext; simp [e,finProdFinEquiv_apply_val]]
    simp [flatten]
  rw [ef _ (by simp [Nat.mul_comm,Nat.add_comm])]

def prepend (D : Row X) (R : Fin n → Row X) : Fin (n+1) → Row X := Fin.cons D R

theorem prefixed (D : Row X) (R : Fin n → Row X) (r : ℝ) :
    run (prepend D R) r = D.action r * run R r := by
  simp only [run,prepend,ordered,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]

end AH.Sweep
