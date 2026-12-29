module

public import Pairing.Jet
public import Pairing.Response
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Second-order heat coefficients from matrices containing two formal derivatives -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator
namespace AH.Second
open GibbsTrace Records

abbrev Index (ι : Type) := (ι ⊕ ι) ⊕ (ι ⊕ ι)
abbrev Quad (ι : Type) := SqR (Index ι)

variable {ι : Type}

def coeff (A B C : SqR ι) : Quad ι := jet (jet A B) (jet B C)

def constant (A : SqR ι) := coeff A 0 0

def expand (f : ι → ℝ) : Index ι → ℝ :=
  Sum.elim (Sum.elim f f) (Sum.elim f f)

theorem zero : constant (0 : SqR ι) = 0 := by simp [constant,coeff,jet_zero]

theorem inj {A B C D E F : SqR ι} : coeff A B C = coeff D E F ↔ A = D ∧ B = E ∧ C = F := by
  simp only [coeff,jet_inj]
  tauto

theorem add (A B C D E F : SqR ι) :
    coeff A B C + coeff D E F = coeff (A+D) (B+E) (C+F) := by simp only [coeff,jet_add]

theorem smul (a : ℝ) (A B C : SqR ι) :
    a • coeff A B C = coeff (a • A) (a • B) (a • C) := by simp only [coeff,jet_smul]

theorem sub (A B C D E F : SqR ι) :
    coeff A B C - coeff D E F = coeff (A-D) (B-E) (C-F) := by
  rw [sub_eq_iff_eq_add,add]
  simp

theorem const_add (A B : SqR ι) : constant (A+B) = constant A + constant B := by
  simp [constant,add]

theorem const_sub (A B : SqR ι) : constant (A-B) = constant A - constant B := by
  simp [constant,sub]

theorem const_smul (a : ℝ) (A : SqR ι) : constant (a • A) = a • constant A := by
  simp [constant,smul]

section
variable [DecidableEq ι]

theorem one : constant (1 : SqR ι) = 1 := by simp [constant,coeff,jet_zero,jet_one]

theorem jet_diagonal (d : ι → ℝ) : jet (diagonal d) 0 = diagonal (Sum.elim d d) := by
  ext (i|i) (j|j) <;> simp [jet,Matrix.diagonal_apply]

theorem const_diagonal (d : ι → ℝ) : constant (diagonal d) = diagonal (expand d) := by
  simp only [constant,coeff,jet_zero,jet_diagonal,expand]
end

variable [Fintype ι]

theorem mul (A B C D E F : SqR ι) :
    coeff A B C * coeff D E F = coeff (A*D) (A*E+B*D) (A*F+(2:ℝ) • (B*E)+C*D) := by
  simp only [coeff,jet_mul,jet_add,two_smul]
  congr 2
  abel

theorem const_mul (A B : SqR ι) : constant (A*B) = constant A * constant B := by
  simp [constant,mul]

theorem mul_left (P A B C : SqR ι) :
    constant P * coeff A B C = coeff (P*A) (P*B) (P*C) := by simp [constant,mul]

theorem mul_right (P A B C : SqR ι) :
    coeff A B C * constant P = coeff (A*P) (B*P) (C*P) := by simp [constant,mul]

def acceleration : Quad ι →ₗ[ℝ] ℝ where
  toFun M := tangent M.toBlocks₁₂
  map_add' M N := map_add tangent M.toBlocks₁₂ N.toBlocks₁₂
  map_smul' r M := map_smul tangent r M.toBlocks₁₂

theorem acceleration_coeff (A B C : SqR ι) : acceleration (coeff A B C) = C.trace := rfl

variable [DecidableEq ι] [Nonempty ι]

theorem first_duhamel (A B C : SqR ι) :
    duhamel (jet A B) (jet 0 C) (jet A B) = jet 0 (duhamel A C A) := by
  have hc := (markL (ι := ι)).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_cont A C A).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume))
  simp only [duhamel,jet_bridge]
  exact hc

theorem acceleration_exp (A B C : SqR ι) :
    acceleration (exp (coeff A B C)) = form A B + (exp A * C).trace := by
  rw [coeff,jet_exp]
  change tangent (duhamel (jet A B) (jet B C) (jet A B)) = _
  have he : jet B C = jet B 0 + jet 0 C := by simp [jet_add]
  have h : duhamel (jet A B) (jet B C) (jet A B) =
      duhamel (jet A B) (jet B 0) (jet A B) + duhamel (jet A B) (jet 0 C) (jet A B) := by
    rw [he]
    simp only [duhamel,bridge,Matrix.mul_add,Matrix.add_mul]
    exact integral_add
      ((bridge_cont _ _ _).intervalIntegrable _ _) ((bridge_cont _ _ _).intervalIntegrable _ _)
  rw [h,map_add,marked_integral,first_duhamel,tangent_jet,duhamel_trace]
  rfl

end AH.Second
