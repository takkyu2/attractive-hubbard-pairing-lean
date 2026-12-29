module

public import Pairing.Acceleration
public import Pairing.Separation
import Mathlib.Tactic.Module

/-! # Lifting the fast-sector theorem to physical curvature coefficients -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace Second

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {D P E B : SqR ι}

theorem Split.lift (s : Split D P E) : Split (constant D) (constant P) (constant E) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [← const_mul,s.pp,s.dp,s.pd,s.de,s.ed,const_sub,Second.one,Second.zero]

omit [Fintype ι] in
theorem PositiveDiagonal.lift (h : PositiveDiagonal D) : PositiveDiagonal (constant D) := by
  obtain ⟨d,rfl,hd⟩ := h
  refine ⟨expand d,const_diagonal _,?_⟩
  rintro ((i|i)|(i|i)) <;> exact hd i

omit [DecidableEq ι] in
theorem single_level {r : ℝ} (he : E * (B*P) = r • (B*P)) (C : SqR ι) :
    effective P E B C = P*(C+r • (B*B))*P := by
  rw [effective,Matrix.mul_assoc P,Matrix.add_mul,Matrix.mul_assoc (B*E),
    Matrix.mul_assoc B E,he,Matrix.mul_smul,Matrix.mul_assoc P (C+_),
    Matrix.add_mul C,Matrix.smul_mul,Matrix.mul_assoc B]

variable [Nonempty ι]

theorem converge (s : Split D P E) (hd : PositiveDiagonal (D+P)) (hp : P*B*P = 0)
    {r : ℝ} (he : E * (B*P) = r • (B*P)) (C : SqR ι) :
    Tendsto (fun u => exp (generator D B C u)) (𝓝[>] 0)
      (𝓝 (P * exp (P*(C+r • (B*B))*P))) := by
  rw [← single_level he C]
  exact separation s hp C hd

theorem lifted (s : Split D P E) (hd : PositiveDiagonal (D+P)) {W J : SqR ι}
    (hp : P*B*P = 0) (hw : P*W*P = 0) (hj : P*J*P = 0)
    {r : ℝ} (he : E * (B*P) = r • (B*P)) (hew : E * (W*P) = r • (W*P))
    (hej : E * (J*P) = r • (J*P)) (C : SqR ι) :
    Tendsto (fun u => exp (coeff (generator D B C u) (u⁻¹ • W) (u⁻¹ • J))) (𝓝[>] 0)
      (𝓝 (constant P * exp (coeff (P*(C+r • (B*B))*P) (P*(r • (B*W+W*B))*P)
        (P*(r • (B*J+(2:ℝ) • (W*W)+J*B))*P)))) := by
  have hs : PositiveDiagonal (constant D + constant P) := by rw [← const_add]; exact hd.lift
  have h₀ : constant P * coeff B W J * constant P = 0 := by
    rw [mul_left,mul_right,hp,hw,hj]
    exact Second.zero
  have h₁ : constant E * (coeff B W J * constant P) = r • (coeff B W J * constant P) := by
    rw [mul_right,mul_left,he,hew,hej,Second.smul]
  have hc := converge s.lift hs h₀ h₁ (constant C)
  simpa only [generator,constant,Second.mul,Second.smul,Second.add,Second.sub,
    smul_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero] using! hc

end AH.Slow
