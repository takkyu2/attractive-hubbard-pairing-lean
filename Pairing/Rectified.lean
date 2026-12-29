module

public import Pairing.Shutter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # A second-order correction pays for dropping simultaneous hops -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace Wire

section
variable {ι : Type} [DecidableEq ι] (A : SqR ι) (q : Doubled ι) (r a u : ℝ)

def rectified : Doubled ι :=
  (1-u*a) • ((1+u • A) ⊗ₖ (1+u • A) + (u • A) ⊗ₖ (u • A)) + (u*r) • q

theorem rectified_symm (ha : A.IsSymm) (hq : q.IsSymm) :
    (rectified A q r a u).IsSymm := by
  have h (B : SqR ι) (hb : B.IsSymm) : (B ⊗ₖ B).IsSymm := by
    change Bᵀ ⊗ₖ Bᵀ = B ⊗ₖ B
    rw [hb.eq]
  exact ((IsSymm.add (h _ (isSymm_one.add (ha.smul u))) (h _ (ha.smul u))).smul _).add
    (hq.smul _)

theorem rectified_zero : rectified A q r a 0 = 1 := by simp [rectified]

variable [Fintype ι]

theorem rectified_deriv :
    HasDerivAt (rectified A q r a) (A ⊗ₖ 1 + 1 ⊗ₖ A + r • q - a • (1 : Doubled ι)) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have h : HasDerivAt (fun u : ℝ => u • A) A 0 := by simpa using! hi.smul_const A
  have h' := h.const_add (1 : SqR ι)
  have hd := (((hi.mul_const a).const_sub 1).fun_smul
    ((kron_deriv h' h').fun_add (kron_deriv h h))).fun_add ((hi.mul_const r).smul_const q)
  simp only [zero_smul,zero_mul,add_zero,sub_zero,one_mul,one_smul,
    kronecker_zero,zero_kronecker,one_kronecker_one] at hd
  unfold rectified
  convert hd using 1 <;> try rfl
  rw [neg_smul]
  abel
end

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (t U μ β : ℝ)

theorem color_symm : (oneColor δ t μ β).IsSymm := by
  have he : (∑ a : Arc X I, transfer (dst δ a) (src δ a)).IsSymm := by
    rw [IsSymm,transpose_sum]
    conv_rhs => rw [← sum_rev]
    simp only [transfer,transpose_mul,transpose_transpose,dst_rev,src_rev]
  exact (he.smul _).add ((show (∑ x : X, occ x).IsSymm by
    simp only [IsSymm,transpose_sum,occ,diagonal_transpose]).smul _)

theorem bare_step (u : ℝ) :
    stepM (H δ t 0 μ) (u*β) =
      1 + u • (oneColor δ t μ β ⊗ₖ 1 + 1 ⊗ₖ oneColor δ t μ β) := by
  have he := generator_eq δ t 0 μ β
  simp only [generator,mul_zero,zero_smul,add_zero] at he
  rw [stepM,he,neg_smul,smul_neg,smul_neg,smul_smul]

theorem bare_cover (u : ℝ) :
    Cover (stepM (H δ t 0 μ) (u*β))
      ((1+u • oneColor δ t μ β) ⊗ₖ (1+u • oneColor δ t μ β) +
        (u • oneColor δ t μ β) ⊗ₖ (u • oneColor δ t μ β))
      ((1+u • oneColor δ t μ β) ⊗ₖ (1+u • oneColor δ t μ β) +
        (u • oneColor δ t μ β) ⊗ₖ (u • oneColor δ t μ β)) := by
  let A := oneColor δ t μ β
  have he : stepM (H δ t 0 μ) (u*β) =
      (1+u • A) ⊗ₖ (1+u • A) + -((u • A) ⊗ₖ (u • A)) := by
    simp only [A,bare_step,add_kronecker,kronecker_add,one_kronecker_one,
      smul_kronecker,kronecker_smul,smul_add]
    abel
  rw [he]
  exact (Cover.atom _ _).add (Cover.atom _ _).neg

def prepaid (M : Sites X) : ℝ → Op X :=
  rectified (oneColor δ t (μ+U/2) β)
    ((∑ p : X × Bool, pin p ⊗ₖ pin p) - (M.card:ℝ) • (1 : Op X))
    (β*U/2) (β*U/2 * Fintype.card X)

theorem prepaid_symm (M : Sites X) (u : ℝ) : (prepaid δ t U μ β M u).IsSymm := by
  apply rectified_symm _ _ _ _ _ (color_symm ..)
  apply IsSymm.sub _ (isSymm_one.smul _)
  rw [IsSymm,transpose_sum]
  refine sum_congr rfl fun p _ => ?_
  have h : (pin p).IsSymm := by
    unfold pin
    split
    · exact diagonal_transpose _
    exact isSymm_one.sub (diagonal_transpose _)
  change (pin p)ᵀ ⊗ₖ (pin p)ᵀ = _
  rw [h.eq]

theorem prepaid_deriv (M : Sites X) :
    HasDerivAt (prepaid δ t U μ β M)
      ((-β) • H δ t U μ - (β*U/2 * M.card) • (1 : Op X)) 0 := by
  rw [← pin_generator,generator]
  have he := rectified_deriv (oneColor δ t (μ+U/2) β)
    ((∑ p : X × Bool, pin p ⊗ₖ pin p) - (M.card:ℝ) • (1 : Op X))
    (β*U/2) (β*U/2 * Fintype.card X)
  unfold prepaid
  convert he using 1
  rw [smul_sub,smul_smul]
  abel

abbrev Mark (X : Type) := Option (X × Bool)
def factor0 (X : Type) [Fintype X] (U β u : ℝ) := 1-u*(β*U/2 * Fintype.card X)

def ordinary (u : ℝ) : Mark X → Op X
  | none => factor0 X U β u • stepM (H δ t 0 (μ+U/2)) (u*β)
  | some p => (u*(β*U/2)) • (pin p ⊗ₖ pin p)

def protectedStep (M : Sites X) (s : Bool) (u : ℝ) :=
  guard M s * prepaid δ t U μ β M u * guard M s

theorem ordinary_cover (M : Sites X) (u : ℝ) (hf : 0 ≤ factor0 X U β u)
    (hr : 0 ≤ u*(β*U/2)) :
    Envelope (fun a => mask M * ordinary δ t U μ β u a * mask M)
      (protectedStep δ t U μ β M false u) (protectedStep δ t U μ β M true u) := by
  let A := oneColor δ t (μ+U/2) β
  let P : Op X := (1+u • A) ⊗ₖ (1+u • A) + (u • A) ⊗ₖ (u • A)
  let f (s : Bool) : Mark X → Op X
    | none => guard M s * (factor0 X U β u • P) * guard M s
    | some p => (u*(β*U/2)) • (allowedRead M s p ⊗ₖ allowedRead M s p)
  have he (s : Bool) : protectedStep δ t U μ β M s u = ∑ a, f s a := by
    rw [Fintype.sum_option]
    change _ = guard M s * (factor0 X U β u • P) * guard M s +
      ∑ p, (u*(β*U/2)) • (allowedRead M s p ⊗ₖ allowedRead M s p)
    rw [← Finset.smul_sum,read_sum,protectedStep,prepaid,rectified,
      Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  refine ⟨f false,f true,?_,he false,he true⟩
  rintro (_|p)
  · exact ((cover_mask M).mul (.smul hf (bare_cover δ t (μ+U/2) β u))).mul (cover_mask M)
  change Cover (mask M * ordinary δ t U μ β u (some p) * mask M) _ _
  rw [ordinary,Matrix.mul_smul,Matrix.smul_mul]
  exact .smul hr (read_cover M p)

end AH.Records
