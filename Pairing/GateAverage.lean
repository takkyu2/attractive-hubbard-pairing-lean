module

public import Pairing.StagedCuts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Integrated simultaneous cuts as a product on the electronic space -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]


section
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

theorem ordered_sum (P : Fin n → α → SqR ι) :
    ordered (fun i => ∑ a, P i a) = ∑ T : Fin n → α, ordered fun i => P i (T i) := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    have hh := ih (fun i => P i.succ)
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) fun _ => α),Fintype.sum_prod_type]
    simp only [ordered,List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    unfold ordered at hh
    rw [hh,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => Finset.mul_sum ..

theorem ordered_smul (a : Fin n → ℝ) (P : Fin n → SqR ι) :
    ordered (fun i => a i • P i) = (∏ i, a i) • ordered P := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    have hh := ih (fun i => a i.succ) (fun i => P i.succ)
    simp only [ordered,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    unfold ordered at hh
    rw [hh,Matrix.smul_mul,Matrix.mul_smul,mul_smul]

end

def twin (P : Single X) : Op X := P ⊗ₖ P

theorem twin_mul (P Q : Single X) : twin (P*Q) = twin P * twin Q :=
  mul_kronecker_mul ..

theorem twin_one (X : Type) [Fintype X] : twin (1 : Single X) = 1 :=
  one_kronecker_one

theorem twin_product (P : Fin n → Single X) :
    ordered (fun j => twin (P j)) = twin (ordered P) :=
  ordered_kron P P

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

def jointStep (u : ℝ) :=
  ∑ a, rates (β*U/2) (β*U/2 * Fintype.card X) u a • twin (letters δ t U μ β i u a).val

theorem joint_zero : jointStep δ t U μ β i 0 = 1 := by
  have h := (consistent δ t (μ+U/2) β i).init
  simp [jointStep,Fintype.sum_option,letters,switched,rates,h,emptyL,twin_one]

theorem joint_deriv :
    HasDerivAt (jointStep δ t U μ β i) ((-β) • H δ t U μ) 0 := by
  let r := β*U/2
  let a := r*Fintype.card X
  let F := freeStep δ t (μ+U/2) β i
  have h := consistent δ t (μ+U/2) β i
  have hf (u : ℝ) : jointStep δ t U μ β i u =
      (1-u*a) • twin (F u).val + (u*r) • ∑ z, twin (pin z) := by
    simp only [jointStep,Fintype.sum_option,rates,letters,switched,← Finset.smul_sum,a,r,F]
  have hi := hasDerivAt_id' (0:ℝ)
  have hd := (((hi.mul_const a).const_sub 1).fun_smul (kron_deriv h.base h.base)).fun_add
    ((hi.mul_const r).smul_const (∑ z, twin (pin z)))
  simp only [h.init,emptyL,zero_mul,sub_zero,one_mul,one_smul,one_kronecker_one] at hd
  rw [← pin_generator,generator,funext hf]
  convert hd using 1 <;> try rfl
  simp only [twin,a,r,neg_smul,sub_eq_add_neg]
  abel

def staged (F : Fin n → Single X) :=
  ordered (fun j => jointStep δ t U μ β i (dt n) * twin (F j))

theorem staged_mass (F : Fin n → Single X) :
    (staged δ t U μ β i F).trace = ∑ T : Record X n,
      mass U β T * (ordered (fun j => board δ t U μ β i T j * F j)).trace^2 := by
  simp only [staged,jointStep,Finset.sum_mul,Matrix.smul_mul,← twin_mul]
  rw [ordered_sum,trace_sum]
  apply sum_congr rfl
  intro T _
  rw [ordered_smul,trace_smul,smul_eq_mul,twin_product,twin,trace_kronecker,sq]
  rfl

theorem cut_total {v w : Fin k → Fin n} {x y : Fin k → X} {F : Fin n → Single X}
    (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ j, F (w j) = f (y j))
    (h0 : ∀ i ∉ slots v ∪ slots w, F i = 1) :
    ∑ T : Record X n, mass U β T *
      (force (spacetime δ t U μ β i T) (nodes I w y) (nodes I v x)).det^2 =
      (staged δ t U μ β i F).trace := by
  have he : Wick.field F (slots v ∪ slots w) = F := by
    funext j
    rw [Wick.field]; split; rfl; exact (h0 _ ‹_›).symm
  rw [staged_mass]
  simp only [cut_identity _ _ _ _ _ _ _ hv hw hd hf hg,Wick.amplitude,he]

end AH.Sweep
