module

public import Pairing.Jet
public import Pairing.Reflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Finite spin-reflection records

There is no division by the one-colour trace. Records with zero amplitude
can carry a nonzero contribution to the squared derivative.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace

structure Letter (ι : Type) where
  val : SqR ι
  dot : SqR ι

variable {ι α : Type}
abbrev Twice (ι : Type) := Tri ((ι × ι) ⊕ (ι × ι))

def lift (P : Letter ι) : Twice ι :=
  jet (jet (P.val ⊗ₖ P.val) (P.val ⊗ₖ P.dot))
      (jet (P.dot ⊗ₖ P.val) (P.dot ⊗ₖ P.dot))

variable [Fintype ι]

def join (P Q : Letter ι) : Letter ι :=
  ⟨P.val*Q.val,P.val*Q.dot + P.dot*Q.val⟩

theorem lift_join (P Q : Letter ι) : lift (join P Q) = lift P * lift Q := by
  simp only [lift,join,jet_mul,jet_add,← mul_kronecker_mul,add_kronecker,kronecker_add]
  congr 1
  congr 1
  abel

def baseL (C : SqR ι) : Twice ι →ₗ[ℝ] ℝ where
  toFun M := (M.toBlocks₁₁.toBlocks₁₁ * (C ⊗ₖ C)).trace
  map_add' M N := by
    change ((M.toBlocks₁₁.toBlocks₁₁ + N.toBlocks₁₁.toBlocks₁₁) * _).trace = _
    rw [add_mul,trace_add]
  map_smul' r M := by
    change ((r • M.toBlocks₁₁.toBlocks₁₁) * _).trace = _
    rw [Matrix.smul_mul,trace_smul]
    rfl

def dotL : Twice ι →ₗ[ℝ] ℝ where
  toFun M := tangent M.toBlocks₁₂
  map_add' M N := map_add tangent M.toBlocks₁₂ N.toBlocks₁₂
  map_smul' r M := map_smul tangent r M.toBlocks₁₂

theorem base_lift (P : Letter ι) (C : SqR ι) :
    baseL C (lift P) = (P.val*C).trace^2 := by
  change ((P.val ⊗ₖ P.val) * (C ⊗ₖ C)).trace = _
  rw [← mul_kronecker_mul,trace_kronecker,sq]

theorem dot_lift (P : Letter ι) : dotL (lift P) = P.dot.trace^2 := by
  change (P.dot ⊗ₖ P.dot).trace = _
  rw [trace_kronecker,sq]

variable [DecidableEq ι]

def emptyL : Letter ι := ⟨1,0⟩

omit [Fintype ι] in
theorem lift_one : lift (emptyL : Letter ι) = 1 := by
  simp only [lift,emptyL,zero_kronecker,kronecker_zero,one_kronecker_one,jet_zero,jet_one]

def chain (L : α → Letter ι) : (n : ℕ) → (Fin n → α) → Letter ι
  | 0, _ => emptyL
  | n+1, R => join (L (R 0)) (chain L n fun i => R i.succ)

def weight (w : α → ℝ) {n : ℕ} (R : Fin n → α) : ℝ := ∏ i, w (R i)

theorem weight_nonneg {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {n : ℕ} (R : Fin n → α) :
    0 ≤ weight w R := prod_nonneg fun i _ => hw (R i)

variable [Fintype α]

def kernel (L : α → Letter ι) (w : α → ℝ) : Twice ι := ∑ a, w a • lift (L a)

theorem fold (L : α → Letter ι) (w : α → ℝ) (n : ℕ) :
    ∑ R : Fin n → α, weight w R • lift (chain L n R) = kernel L w ^ n := by
  induction n with
  | zero => simp [weight,chain,lift_one]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) fun _ => α),Fintype.sum_prod_type,
      pow_succ',← ih,kernel,Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun R _ => ?_
    rw [weight,Fin.prod_univ_succ,chain,lift_join]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,weight,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (w a)]

def block (K X Y : Doubled ι) : Twice ι := jet (jet K Y) (jet X 0)

variable [Nonempty ι]

theorem base_exp (K X Y : Doubled ι) (C : SqR ι) :
    baseL C (exp (block K X Y)) = (exp K * (C ⊗ₖ C)).trace := by
  rw [block,jet_exp,jet_exp]
  rfl

theorem dot_exp (K X Y : Doubled ι) :
    dotL (exp (block K X Y)) = Wire.sus K Y X := by
  rw [block,jet_exp]
  exact marked_integral K X Y

variable {L : ℝ → α → Letter ι} {w : ℝ → α → ℝ} {K X Y : Doubled ι}

theorem record_limit
    (h : HasDerivAt (fun u => kernel (L u) (w u)) (block K X Y) 0)
    (h₀ : kernel (L 0) (w 0) = 1) (C : SqR ι) :
    Tendsto (fun n => ∑ R : Fin n → α, weight (w (dt n)) R *
      ((chain (L (dt n)) n R).val*C).trace^2) atTop (𝓝 (exp K * (C ⊗ₖ C)).trace) ∧
    Tendsto (fun n => ∑ R : Fin n → α, weight (w (dt n)) R *
      (chain (L (dt n)) n R).dot.trace^2) atTop (𝓝 (Wire.sus K Y X)) := by
  have ht := product_limit h h₀
  constructor
  · rw [← base_exp K X Y C]
    refine ((baseL C).toContinuousLinearMap.continuous.continuousAt.tendsto.comp ht).congr ?_
    intro n
    change baseL C ((kernel _ _)^n) = _
    rw [← fold,map_sum]
    simp only [map_smul,base_lift,smul_eq_mul]
  · rw [← dot_exp]
    refine ((dotL (ι := ι)).toContinuousLinearMap.continuous.continuousAt.tendsto.comp ht).congr ?_
    intro n
    change dotL ((kernel _ _)^n) = _
    rw [← fold,map_sum]
    simp only [map_smul,dot_lift,smul_eq_mul]

end AH.Records
