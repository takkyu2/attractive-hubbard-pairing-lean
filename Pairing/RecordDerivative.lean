module

public import Pairing.PinModel
import Mathlib.Tactic.Ring

/-! # The tangent of each record really is a derivative -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace

variable {ι α : Type} [Fintype ι] [DecidableEq ι] (A D : SqR ι) (Q : α → SqR ι) (u : ℝ)

def vary (r : ℝ) (a : Option α) :=
  (letters (A + r • D) D Q u a).val

theorem vary_zero (a : Option α) : vary A D Q u 0 a = (letters A D Q u a).val := by
  simp [vary]

theorem vary_deriv (a : Option α) :
    HasDerivAt (fun r => vary A D Q u r a) (letters A D Q u a).dot 0 := by
  cases a
  · have he : HasDerivAt (fun r : ℝ => A + r • D) D 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add A)
    simpa only [Pi.smul_apply,zero_smul,add_zero] using! duhamel_deriv (he.const_smul u)
  exact hasDerivAt_const _ _

variable {n : ℕ}

theorem chain_val (L : α → Letter ι) (R : Fin n → α) :
    (chain L n R).val = (List.ofFn (fun i => (L (R i)).val)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,List.ofFn_succ,List.prod_cons]
    exact congrArg ((L (R 0)).val * ·) (ih (fun i => R i.succ))

theorem chain_deriv (R : Fin n → Option α) :
    HasDerivAt (fun r => (List.ofFn (fun i => vary A D Q u r (R i))).prod)
      (chain (letters A D Q u) n R).dot 0 := by
  induction n with
  | zero =>
    simpa only [List.ofFn_zero,List.prod_nil,chain,emptyL] using!
      hasDerivAt_const (0:ℝ) (1 : SqR ι)
  | succ n ih =>
    have h := (vary_deriv A D Q u (R 0)).fun_mul (ih (fun i => R i.succ))
    simp only [vary_zero] at h
    simp only [chain,join,List.ofFn_succ,List.prod_cons,chain_val]
    simpa only [add_comm] using! h

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) (R : Record X n)

def weightTrace (r : ℝ) :=
  (List.ofFn (fun k => vary (oneColor δ t (μ+U/2) β) (oneSkew δ t i) pin (dt n) r (R k))).prod.trace

theorem weightTrace_zero : weightTrace δ t U μ β i R 0 = (record δ t U μ β i R).val.trace := by
  simp only [weightTrace,vary_zero,record,chain_val]

theorem record_deriv : HasDerivAt (weightTrace δ t U μ β i R) (record δ t U μ β i R).dot.trace 0 :=
  (traceLinearMap (Bits X) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (chain_deriv (oneColor δ t (μ+U/2) β) (oneSkew δ t i) pin (dt n) R)

end AH.Records
