module

public import Pairing.Peierls
public import Pairing.Pressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-!
# Matrix exponential with complex hopping

The integral derivative and the sine/cosine differentiation are adapted
from Kou Misaki, takkyu2/cubic-bose-hubbard-bec-lean (BH/Equilibrium.lean) (Apache-2.0). We work in
the original basis. In particular, there is no spectral gap assumption.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator ComplexConjugate

namespace AH.Flux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := Matrix ι ι ℂ

@[fun_prop] theorem exp_mat_continuous (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (exp : Mat ι → Mat ι) :=
  exp_continuous

def bridge (A B C : Mat ι) (s : ℝ) : Mat ι :=
  exp (s • A) * B * exp ((1 - s) • C)

def integralOp (A B C : Mat ι) : Mat ι := ∫ s in (0:ℝ)..1, bridge A B C s

theorem bridge_continuous (A B C : Mat ι) : Continuous (bridge A B C) := by
  unfold bridge
  fun_prop

theorem integralOp_continuous (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (fun w : Mat ι × Mat ι × Mat ι => integralOp w.1 w.2.1 w.2.2) := by
  apply continuous_parametric_intervalIntegral_of_continuous'
    (f := fun w : Mat ι × Mat ι × Mat ι => bridge w.1 w.2.1 w.2.2)
  unfold Function.uncurry bridge
  fun_prop

theorem bridge_hasDerivAt (A B C : Mat ι) (s : ℝ) :
    HasDerivAt (bridge A B C) (bridge A (A * B - B * C) C s) s := by
  have h := ((hasDerivAt_exp_smul_const A s).mul_const B).fun_mul
    ((hasDerivAt_exp_smul_const' C (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1))
  unfold bridge
  simpa only [Function.comp_def, neg_smul, one_smul, mul_neg, neg_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg] using! h

theorem integralOp_eval (A B C : Mat ι) :
    integralOp A (A*B - B*C) C = exp A * B - B * exp C := by
  have h := integral_eq_sub_of_hasDerivAt (fun s _ => bridge_hasDerivAt A B C s)
    ((bridge_continuous A (A*B - B*C) C).intervalIntegrable (0:ℝ) 1)
  simpa only [integralOp, bridge, sub_self, sub_zero, one_smul, zero_smul, exp_zero,
    mul_one, one_mul] using! h

theorem integralOp_scale (A B C : Mat ι) (t : ℝ) :
    integralOp A (t • B) C = t • integralOp A B C := by
  simp only [integralOp, bridge, Matrix.mul_smul, Matrix.smul_mul, integral_smul]

theorem integralOp_sub (A C : Mat ι) :
    integralOp A (A - C) C = exp A - exp C := by
  simpa only [mul_one, one_mul] using integralOp_eval A 1 C

theorem mat_exp_derivative {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => exp (Q x)) (integralOp (Q a) P (Q a)) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have ht := (integralOp_continuous ι).continuousAt.tendsto.comp
    (hc.prodMk_nhds ((hasDerivAt_iff_tendsto_slope.mp h).prodMk_nhds
      (tendsto_const_nhds (x := Q a))))
  refine ht.congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply, slope, vsub_eq_sub, integralOp_scale, integralOp_sub]

theorem entry_integralOp (A B C : Mat ι) (i k : ι) :
    integralOp A B C i k = ∫ s in (0:ℝ)..1, bridge A B C s i k :=
  ((Matrix.entryLinearMap ℝ ℂ i k : Mat ι →ₗ[ℝ] ℂ).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_continuous A B C).intervalIntegrable (0:ℝ) 1)).symm

theorem trace_integralOp (A B : Mat ι) : (integralOp A B A).trace = (exp A * B).trace := by
  have he (s : ℝ) : (bridge A B A s).trace = (exp A * B).trace := by
    have h : Commute ((1-s) • A) (s • A) := ((Commute.refl A).smul_left _).smul_right _
    rw [bridge, trace_mul_cycle, ← Matrix.exp_add_of_commute _ _ h, ← add_smul,
      sub_add_cancel, one_smul]
  have ht := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) ((bridge_continuous A B A).intervalIntegrable (0:ℝ) 1)
  change (∫ s in (0:ℝ)..1, (bridge A B A s).trace) = (integralOp A B A).trace at ht
  simp only [← ht, he, integral_const, sub_zero, one_smul]

omit [DecidableEq ι] in
theorem tr_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => (Q x).trace) P.trace a :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a h

theorem tr_exp_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => (exp (Q x)).trace) (exp (Q a) * P).trace a := by
  have he := tr_deriv (mat_exp_derivative h)
  rw [trace_integralOp] at he
  exact he

theorem real_deriv {f : ℝ → ℂ} {b : ℂ} {x : ℝ} (h : HasDerivAt f b x) :
    HasDerivAt (fun y => (f y).re) b.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

def velocity (D J : Matrix ι ι ℝ) (a : ℝ) : Mat ι :=
  (Real.sin a : ℂ) • complexify D + ((Real.cos a : ℂ) * Complex.I) • complexify J

omit [Fintype ι] [DecidableEq ι] in
theorem field_zero (A : Matrix ι ι ℝ) (D J : Matrix ι ι ℝ) :
    field A D J 0 = complexify A := by simp [field]

omit [Fintype ι] [DecidableEq ι] in
theorem velocity_zero (D J : Matrix ι ι ℝ) :
    velocity D J 0 = Complex.I • complexify J := by simp [velocity]

omit [DecidableEq ι] in
theorem field_deriv (A : Matrix ι ι ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (field A D J) (velocity D J a) a := by
  have he := (((Real.hasDerivAt_cos a).const_sub 1).ofReal_comp.smul_const (complexify D)).const_add
    (complexify A)
  simpa only [field, velocity, neg_neg, Pi.add_def] using!
    he.add (((Real.hasDerivAt_sin a).ofReal_comp.mul_const Complex.I).smul_const (complexify J))

omit [DecidableEq ι] in
theorem velocity_deriv (D J : Matrix ι ι ℝ) :
    HasDerivAt (velocity D J) (complexify D) 0 := by
  have he := ((Real.hasDerivAt_sin 0).ofReal_comp.smul_const (complexify D)).add
    (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const Complex.I).smul_const (complexify J))
  simpa only [velocity, Real.sin_zero, Real.cos_zero, neg_zero, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, zero_smul, one_smul, add_zero, Pi.add_def] using! he

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_star (D : Matrix ι ι ℝ) : (complexify D)ᴴ = complexify Dᵀ := by
  ext i k
  simp [complexify]

omit [DecidableEq ι] in
theorem complexify_mul (D J : Matrix ι ι ℝ) :
    complexify (D * J) = complexify D * complexify J :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype ι] in
theorem complexify_one : complexify (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_neg (D : Matrix ι ι ℝ) : complexify (-D) = -complexify D := by
  ext i k
  simp [complexify]

omit [Fintype ι] [DecidableEq ι] in
theorem field_hermitian {A D J : Matrix ι ι ℝ} (ha : A.IsSymm)
    (hD : Dᵀ = D) (hJ : Jᵀ = -J) (a : ℝ) :
    (field A D J a).IsHermitian := by
  simp only [IsHermitian, field, conjTranspose_add, ha.eq, conjTranspose_smul,
    complexify_star, hD, hJ, complexify_neg, Complex.star_def, Complex.conj_ofReal,
    map_mul, Complex.conj_I, mul_neg, neg_smul, smul_neg, neg_neg]



def embed : Matrix ι ι ℝ →ₐ[ℝ] Mat ι := (Algebra.ofId ℝ ℂ).mapMatrix

theorem embed_eq (A : Matrix ι ι ℝ) : embed A = complexify A := rfl

theorem complexify_exp (A : Matrix ι ι ℝ) : complexify (exp A) = exp (complexify A) :=
  map_exp embed embed.toLinearMap.continuous_of_finiteDimensional A

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    complexify (r • A) = r • complexify A := by
  ext
  simp [complexify, Complex.real_smul]

omit [DecidableEq ι] in
theorem complexify_trace (A : Matrix ι ι ℝ) : (complexify A).trace = (A.trace : ℂ) := by
  simp [complexify, trace, Complex.ofReal_sum]

theorem complexify_integral (A B C : Matrix ι ι ℝ) :
    complexify (duhamel A B C) = integralOp (complexify A) (complexify B) (complexify C) := by
  have h := (embed (ι := ι)).toLinearMap.toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) ((AH.bridge_cont A B C).intervalIntegrable (0:ℝ) 1)
  change (∫ s in (0:ℝ)..1, complexify (AH.bridge A B C s)) = complexify (duhamel A B C) at h
  simp only [← h, integralOp, bridge, AH.bridge, complexify_mul, complexify_exp, complexify_smul]

theorem integralOp_cscale (A B C : Mat ι) (z : ℂ) :
    integralOp A (z • B) C = z • integralOp A B C := by
  simp only [integralOp, bridge, Matrix.mul_smul, Matrix.smul_mul, integral_smul]


omit [DecidableEq ι] in
theorem trace_square {A : Mat ι} (h : A ≠ 0) :
    0 < (Aᴴ * A).trace.re ∧ (Aᴴ * A).trace.im = 0 := by
  have eq : (Aᴴ * A).trace = ((∑ i, ∑ j, Complex.normSq (A j i) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
  obtain ⟨i,j,he⟩ : ∃ i j, A j i ≠ 0 := by
    by_contra! k
    exact h (Matrix.ext fun j i => k i j)
  rw [eq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨sum_pos' (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨i, mem_univ _, sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,mem_univ _,Complex.normSq_pos.mpr he⟩⟩, rfl⟩

theorem trace_positive [Nonempty ι] {A : Mat ι} (h : A.IsHermitian) :
    0 < (exp A).trace.re ∧ (exp A).trace.im = 0 := by
  have hh := (h.smul (show IsSelfAdjoint (1/2 : ℝ) by simp [IsSelfAdjoint])).exp
  have he := trace_square (Matrix.isUnit_exp ((1/2:ℝ) • A)).ne_zero
  rw [hh.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num, one_smul] at he
  exact he

end AH.Flux
