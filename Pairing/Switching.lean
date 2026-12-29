module

public import Pairing.RecordDerivative
public import Pairing.TimeGauge
import Mathlib.Tactic.Abel

/-! # Replacing the free propagator by any sweep with the correct tangents -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

structure Consistent (F : ℝ → Letter ι) (A D : SqR ι) : Prop where
  init : F 0 = emptyL
  base : HasDerivAt (fun u => (F u).val) A 0
  diff : HasDerivAt (fun u => (F u).dot) D 0

variable {F G : ℝ → Letter ι} {A B D E : SqR ι}

theorem Consistent.combine (h : Consistent F A D) (k : Consistent G B E) :
    Consistent (fun u => join (F u) (G u)) (A+B) (D+E) := by
  refine ⟨?_,?_,?_⟩
  · simp [h.init,k.init,emptyL,join]
  · simpa only [h.init,k.init,emptyL,one_mul,mul_one,add_comm] using! h.base.fun_mul k.base
  simpa only [h.init,k.init,emptyL,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,add_comm] using!
    (h.base.fun_mul k.diff).fun_add (h.diff.fun_mul k.base)

theorem Consistent.doubled (h : Consistent F A D) :
    HasDerivAt (fun u => lift (F u)) (block (A ⊗ₖ 1 + 1 ⊗ₖ A) (D ⊗ₖ 1) (1 ⊗ₖ D)) 0 := by
  have hd := jet_deriv (jet_deriv (kron_deriv h.base h.base) (kron_deriv h.base h.diff))
    (jet_deriv (kron_deriv h.diff h.base) (kron_deriv h.diff h.diff))
  simpa only [h.init,emptyL,zero_kronecker,kronecker_zero,add_zero,zero_add,
    add_comm ((1 : SqR ι) ⊗ₖ A)] using! hd

def switched (F : ℝ → Letter ι) (q : α → SqR ι) (u : ℝ) : Option α → Letter ι
  | none => F u
  | some p => ⟨q p,0⟩

variable [Fintype α] (q : α → SqR ι) (r a : ℝ)

omit [DecidableEq ι] [Fintype ι] in
theorem kernel_switched (u : ℝ) :
    kernel (switched F q u) (rates r a u) =
      (1-u*a) • lift (F u) + (u*r) • jet (jet (∑ i, q i ⊗ₖ q i) 0) 0 := by
  rw [kernel,Fintype.sum_option]
  simp only [rates,switched,← Finset.smul_sum]
  congr 2
  simp only [lift,zero_kronecker,kronecker_zero,jet_sum,Finset.sum_const_zero,jet_zero]

omit [Fintype ι] in
theorem Consistent.at_zero (h : Consistent F A D) :
    kernel (switched F q 0) (rates r a 0) = 1 := by
  rw [kernel_switched,h.init,lift_one]
  simp

theorem Consistent.step (h : Consistent F A D) :
    HasDerivAt (fun u => kernel (switched F q u) (rates r a u))
      (block (generator A r q - a • (1 : Doubled ι)) (D ⊗ₖ 1) (1 ⊗ₖ D)) 0 := by
  simp_rw [kernel_switched]
  have hd := hasDerivAt_id' (0:ℝ)
  have he := (((hd.mul_const a).const_sub 1).fun_smul h.doubled).fun_add
    ((hd.mul_const r).smul_const (jet (jet (∑ i, q i ⊗ₖ q i) 0) 0))
  simp only [h.init,lift_one,one_mul,zero_mul,sub_zero,one_smul] at he
  convert he using 1 <;> try rfl
  rw [← jet_one (ι := ((ι × ι) ⊕ (ι × ι))),← jet_one (ι := ι × ι)]
  simp only [block,generator,jet_smul,jet_add,smul_zero,add_zero]
  simp only [jet_inj,and_true,neg_smul,sub_eq_add_neg]
  abel

omit [Fintype α] in
theorem swept {f : ℝ → α → Letter ι} {H J : α → SqR ι}
    (h : ∀ x, Consistent (fun u => f u x) (H x) (J x))
    {n : ℕ} (R : Fin n → α) :
    Consistent (fun u => chain (f u) n R) (∑ i, H (R i)) (∑ i, J (R i)) := by
  induction n with
  | zero =>
    simp only [chain,Finset.univ_eq_empty,Finset.sum_empty]
    exact ⟨rfl,hasDerivAt_const ..,hasDerivAt_const ..⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact (h (R 0)).combine (ih fun i => R i.succ)

omit [Fintype α] in
theorem chain_velocity {L : α → Letter ι} {P : ℝ → α → SqR ι}
    (h : ∀ i, HasDerivAt (fun r => P r i) (L i).dot 0)
    (h₀ : ∀ i, P 0 i = (L i).val) {n : ℕ} (R : Fin n → α) :
    HasDerivAt (fun r => Wick.ordered (fun i => P r (R i))) (chain L n R).dot 0 := by
  induction n with
  | zero =>
    simpa only [Wick.ordered,List.ofFn_zero,List.prod_nil,chain,emptyL] using!
      hasDerivAt_const (0:ℝ) (1 : SqR ι)
  | succ n ih =>
    have he := (h (R 0)).fun_mul (ih (fun i => R i.succ))
    simp only [Wick.ordered,h₀] at he
    simp only [Wick.ordered,chain,join,List.ofFn_succ,List.prod_cons,chain_val]
    simpa only [add_comm] using! he

end AH.Records
