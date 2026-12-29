module

public import Pairing.Switching
import Mathlib.Tactic.Ring

/-! # One ordered product of elementary shears in a short free step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records

variable {X I : Type} [Fintype X] [AddCommGroup X]
  (δ : I → X) (t μ β : ℝ) (i : I)

abbrev Index (X I : Type) := Arc X I ⊕ X

def head : Index X I → X := Sum.elim (dst δ) id
def tail : Index X I → X := Sum.elim (src δ) id

def rate (t μ β : ℝ) : Index X I → ℝ := Sum.elim (fun _ => β*t) (fun _ => β*μ)

def speed (t : ℝ) (i : I) : Index X I → ℝ :=
  Sum.elim (fun a => if a.1.2 = i then (if a.2 then t else -t) else 0) (fun _ => 0)

def T (l : Index X I) := transfer (head δ l) (tail δ l)

def shear (u : ℝ) (l : Index X I) : Letter (Bits X) :=
  ⟨1 + (u*rate t μ β l) • T δ l,(u*speed t i l) • T δ l⟩

theorem shear_consistent (l : Index X I) :
    Consistent (fun u => shear δ t μ β i u l) (rate t μ β l • T δ l)
      (speed t i l • T δ l) := by
  refine ⟨by simp [shear,emptyL],?_,?_⟩
  · simpa only [one_mul] using!
      ((((hasDerivAt_id' (0:ℝ)).mul_const (rate t μ β l)).smul_const (T δ l)).const_add 1)
  simpa only [one_mul] using!
    (((hasDerivAt_id' (0:ℝ)).mul_const (speed t i l)).smul_const (T δ l))

variable [Fintype I]

theorem totals : ∑ l, rate t μ β l • T δ l = oneColor δ t μ β := by
  rw [Fintype.sum_sum_type]
  simp only [T,rate,head,tail,Sum.elim_inl,Sum.elim_inr,id_eq,← Finset.smul_sum,
    transfer,ft_f,oneColor]

theorem signed_total : ∑ l, speed t i l • T δ l = oneSkew δ t i := by
  rw [Fintype.sum_sum_type]
  simp only [T,speed,head,tail,Sum.elim_inl,Sum.elim_inr,zero_smul,sum_const_zero,add_zero,
    Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,
    ite_smul,neg_smul,dst,src,sum_add_distrib]
  simp only [Finset.sum_ite_eq',mem_univ,ite_true,oneSkew,transpose_smul,transpose_sum,
    transfer,transpose_mul,transpose_transpose,Finset.smul_sum,sum_neg_distrib,sub_eq_add_neg]

abbrev width (X I : Type) [Fintype X] [Fintype I] := Fintype.card (Index X I)

def order (X I : Type) [Fintype X] [Fintype I] : Fin (width X I) ≃ Index X I :=
  (Fintype.equivFin _).symm

def freeStep (u : ℝ) :=
  chain (shear δ t μ β i u) (width X I) (order X I)

theorem consistent : Consistent (freeStep δ t μ β i) (oneColor δ t μ β) (oneSkew δ t i) := by
  have h := swept (f := shear δ t μ β i) (H := fun l => rate t μ β l • T δ l)
    (J := fun l => speed t i l • T δ l) (shear_consistent δ t μ β i) (order X I)
  rw [Equiv.sum_comp (order X I) (fun l => rate t μ β l • T δ l),
    Equiv.sum_comp (order X I) (fun l => speed t i l • T δ l),totals,signed_total] at h
  exact h

end AH.Sweep
