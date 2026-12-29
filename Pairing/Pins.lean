module

public import Pairing.Letters
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # A discrete approximation with a common pin or free motion at each time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem jet_deriv {f g : ℝ → SqR ι} {A B : SqR ι}
    (h : HasDerivAt f A 0) (k : HasDerivAt g B 0) :
    HasDerivAt (fun u => jet (f u) (g u)) (jet A B) 0 :=
  (jetL (ι := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h.prodMk k)

omit [DecidableEq ι] in
theorem kron_deriv {f g : ℝ → SqR ι} {A B : SqR ι}
    (h : HasDerivAt f A 0) (k : HasDerivAt g B 0) :
    HasDerivAt (fun u => f u ⊗ₖ g u) (f 0 ⊗ₖ B + A ⊗ₖ g 0) 0 := by
  let T : SqR ι →ₗ[ℝ] SqR ι →ₗ[ℝ] Doubled ι := kroneckerBilinear
  let S : SqR ι →L[ℝ] SqR ι →L[ℝ] Doubled ι :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := S) (fun _ => h) (fun _ => k)

def extract : Tri ι →ₗ[ℝ] SqR ι where
  toFun M := M.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def free (A D : SqR ι) (u : ℝ) : Letter ι :=
  ⟨exp (u • A),duhamel (u • A) (u • D) (u • A)⟩

theorem free_zero (A D : SqR ι) : free A D 0 = emptyL := by
  simp [free,emptyL,duhamel,bridge]

variable [Nonempty ι]

theorem free_deriv (A D : SqR ι) :
    HasDerivAt (fun u => lift (free A D u)) (block (A ⊗ₖ 1 + 1 ⊗ₖ A)
      (D ⊗ₖ 1) (1 ⊗ₖ D)) 0 := by
  have h (M : SqR ι) : HasDerivAt (fun u : ℝ => exp (u • M)) M 0 := by
    simpa using! hasDerivAt_exp_smul_const M (0:ℝ)
  have h₁ : HasDerivAt (fun u => (free A D u).val) A 0 := h A
  have h₂ : HasDerivAt (fun u => (free A D u).dot) D 0 := by
    have he : HasDerivAt (fun u : ℝ => exp (u • jet A D)) (jet A D) 0 := by
      simpa using! hasDerivAt_exp_smul_const (jet A D) (0:ℝ)
    have hd := (extract (ι := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 he
    simp only [Function.comp_def,jet_smul,jet_exp] at hd
    exact hd
  have hd := jet_deriv (jet_deriv (kron_deriv h₁ h₁) (kron_deriv h₁ h₂))
    (jet_deriv (kron_deriv h₂ h₁) (kron_deriv h₂ h₂))
  simpa only [free_zero,emptyL,zero_kronecker,kronecker_zero,add_zero,zero_add,
    add_comm ((1 : SqR ι) ⊗ₖ A)] using! hd

def letters (A D : SqR ι) (q : α → SqR ι) (u : ℝ) : Option α → Letter ι
  | none => free A D u
  | some a => ⟨q a,0⟩

def rates (r a u : ℝ) : Option α → ℝ
  | none => 1 - u*a
  | some _ => u*r

theorem rates_nn {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ i : Option α, 0 ≤ rates r a (dt n) i := by
  have he : Tendsto (fun n => dt n*a) atTop (𝓝 0) := by simpa using Wire.dt_zero.mul_const a
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rintro (_|i)
  · exact sub_nonneg.mpr hn.le
  · exact mul_nonneg (by unfold dt; positivity) hr

variable [Fintype α] (A D : SqR ι) (q : α → SqR ι) (r a : ℝ)

omit [Nonempty ι] in
theorem kernel_letters (u : ℝ) :
    kernel (letters A D q u) (rates r a u) =
      (1-u*a) • lift (free A D u) + (u*r) • jet (jet (∑ i, q i ⊗ₖ q i) 0) 0 := by
  rw [kernel,Fintype.sum_option]
  simp only [rates,letters,← Finset.smul_sum]
  congr 2
  simp only [lift,zero_kronecker,kronecker_zero,jet_sum,Finset.sum_const_zero,jet_zero]

omit [Nonempty ι] in
theorem kernel_letters_zero : kernel (letters A D q 0) (rates r a 0) = 1 := by
  rw [kernel_letters,free_zero,lift_one]
  simp

theorem kernel_letters_deriv :
    HasDerivAt (fun u => kernel (letters A D q u) (rates r a u))
      (block (generator A r q - a • (1 : Doubled ι)) (D ⊗ₖ 1) (1 ⊗ₖ D)) 0 := by
  simp_rw [kernel_letters]
  have h := hasDerivAt_id' (0:ℝ)
  have he := (((h.mul_const a).const_sub 1).fun_smul (free_deriv A D)).fun_add
    ((h.mul_const r).smul_const (jet (jet (∑ i, q i ⊗ₖ q i) 0) 0))
  simp only [free_zero,lift_one,one_mul,zero_mul,sub_zero,one_smul] at he
  convert he using 1 <;> try rfl
  rw [← jet_one (ι := ((ι × ι) ⊕ (ι × ι))),← jet_one (ι := ι × ι)]
  simp only [block,generator,jet_smul,jet_add,smul_zero,add_zero]
  simp only [jet_inj,and_true,neg_smul,sub_eq_add_neg]
  abel

end AH.Records
