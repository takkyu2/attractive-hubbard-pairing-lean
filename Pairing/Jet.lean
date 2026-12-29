module

public import Pairing.Susceptibility
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # First derivatives in upper triangular blocks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace intervalIntegral Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace
variable {ι : Type}

abbrev Tri (ι : Type) := SqR (ι ⊕ ι)

def jet (A B : SqR ι) : Tri ι := fromBlocks A B 0 A

theorem jet_inj {A B C D : SqR ι} : jet A B = jet C D ↔ A = C ∧ B = D := by
  simp only [jet,fromBlocks_inj]
  tauto

theorem jet_add (A B C D : SqR ι) : jet A B + jet C D = jet (A+C) (B+D) := by
  simp only [jet,fromBlocks_add,add_zero]

theorem jet_smul (r : ℝ) (A B : SqR ι) : r • jet A B = jet (r • A) (r • B) := by
  simp only [jet,fromBlocks_smul,smul_zero]

theorem jet_zero : jet (0 : SqR ι) 0 = 0 := fromBlocks_zero

theorem jet_one [DecidableEq ι] : jet (1 : SqR ι) 0 = 1 := fromBlocks_one

theorem jet_sum {α : Type} [Fintype α] (A B : α → SqR ι) :
    ∑ i, jet (A i) (B i) = jet (∑ i, A i) (∑ i, B i) := by
  generalize (univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,jet_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,sum_insert hi,ih,jet_add]

def jetL : SqR ι × SqR ι →ₗ[ℝ] Tri ι where
  toFun p := jet p.1 p.2
  map_add' _ _ := (jet_add _ _ _ _).symm
  map_smul' _ _ := (jet_smul _ _ _).symm

def markL : SqR ι →ₗ[ℝ] Tri ι where
  toFun B := jet 0 B
  map_add' B C := by simp only [jet_add,add_zero]
  map_smul' r B := by simp only [RingHom.id_apply,jet_smul,smul_zero]

variable [Fintype ι]

def tangent : Tri ι →ₗ[ℝ] ℝ where
  toFun M := M.toBlocks₁₂.trace
  map_add' M N := trace_add M.toBlocks₁₂ N.toBlocks₁₂
  map_smul' r M := trace_smul r M.toBlocks₁₂

theorem tangent_jet (A B : SqR ι) : tangent (jet A B) = B.trace := rfl

theorem jet_mul (A B C D : SqR ι) : jet A B * jet C D = jet (A*C) (A*D+B*C) := by
  simp only [jet,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero]

theorem tangent_cycle (A B C D : SqR ι) :
    tangent (jet A B * jet C D) = tangent (jet C D * jet A B) := by
  rw [jet_mul,jet_mul,tangent_jet,tangent_jet,trace_add,trace_add,
    trace_mul_comm A,trace_mul_comm B,add_comm]

variable [DecidableEq ι]

theorem jet_pow (A B : SqR ι) (n : ℕ) : ∃ C, (jet A B)^n = jet (A^n) C := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,pow_zero,jet_one]⟩
  | succ n ih =>
    obtain ⟨C,h⟩ := ih
    rw [pow_succ,h,jet_mul,pow_succ]
    exact ⟨_,rfl⟩

variable [Nonempty ι]

theorem euler_exp (A : SqR ι) :
    Tendsto (fun n => (1 + dt n • A)^n) atTop (𝓝 (exp A)) := by
  apply product_limit (f := fun t => 1 + t • A) _ (by simp)
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1

theorem jet_exp_sides (A B C : SqR ι) :
    exp (jet A B) * jet 0 C = jet 0 (exp A * C) ∧
    jet 0 C * exp (jet A B) = jet 0 (C * exp A) := by
  have h (n : ℕ) : ∃ D, (1 + dt n • jet A B)^n = jet ((1 + dt n • A)^n) D := by
    rw [jet_smul,← jet_one,jet_add]
    exact jet_pow _ _ _
  have hc := (markL (ι := ι)).toContinuousLinearMap.continuous
  constructor
  · refine tendsto_nhds_unique ((euler_exp (jet A B)).mul_const (jet 0 C))
      ((hc.continuousAt.tendsto.comp ((euler_exp A).mul_const C)).congr ?_)
    intro n
    obtain ⟨D,hd⟩ := h n
    rw [hd,jet_mul,mul_zero,mul_zero,add_zero]
    rfl
  · refine tendsto_nhds_unique ((euler_exp (jet A B)).const_mul (jet 0 C))
      ((hc.continuousAt.tendsto.comp ((euler_exp A).const_mul C)).congr ?_)
    intro n
    obtain ⟨D,hd⟩ := h n
    rw [hd,jet_mul,zero_mul,zero_mul,zero_add]
    rfl

theorem jet_bridge (A B C : SqR ι) (t : ℝ) :
    bridge (jet A B) (jet 0 C) (jet A B) t = jet 0 (bridge A C A t) := by
  rw [bridge,jet_smul,jet_smul,(jet_exp_sides _ _ _).1,(jet_exp_sides _ _ _).2,bridge]

theorem jet_exp (A B : SqR ι) : exp (jet A B) = jet (exp A) (duhamel A B A) := by
  let P : Tri ι := fromBlocks 0 0 0 1
  have hd : jet A B * P - P * jet A B = jet 0 B := by
    simp only [P,jet,fromBlocks_multiply,mul_zero,zero_mul,mul_one,one_mul,
      zero_add,add_zero,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_neg_cancel]
  have he := duhamel_eval (jet A B) P (jet A B)
  rw [hd] at he
  have hc := (markL (ι := ι)).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_cont A B A).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume))
  have hg : duhamel (jet A B) (jet 0 B) (jet A B) = jet 0 (duhamel A B A) := by
    simp only [duhamel,jet_bridge]
    exact hc
  rw [hg] at he
  obtain ⟨h₁,h₂⟩ := jet_exp_sides A B 1
  obtain ⟨a,b,c,d,hm⟩ : ∃ a b c d : SqR ι, exp (jet A B) = fromBlocks a b c d :=
    ⟨_,_,_,_,(fromBlocks_toBlocks _).symm⟩
  rw [hm] at h₁ h₂ he ⊢
  simp only [P,jet,fromBlocks_multiply,mul_zero,zero_mul,mul_one,one_mul,
    zero_add,add_zero,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_neg_cancel,
    fromBlocks_inj] at h₁ h₂ he ⊢
  exact ⟨h₁.2.1,he.2.1.symm,h₁.2.2.2,h₂.2.1⟩


theorem marked_integral (K X Y : SqR ι) :
    tangent (duhamel (jet K Y) (jet X 0) (jet K Y)) = Wire.sus K Y X := by
  have hb (s : ℝ) :
      tangent (bridge (jet K Y) (jet X 0) (jet K Y) s) = Wire.sus K Y X := by
    have hc : tangent (exp (s • jet K Y) * jet X 0 * exp ((1-s) • jet K Y)) =
        tangent (exp ((1-s) • jet K Y) * (exp (s • jet K Y) * jet X 0)) := by
      rw [jet_smul,jet_smul,jet_exp,jet_exp,jet_mul]
      exact tangent_cycle _ _ _ _
    rw [bridge,hc,← mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul,sub_add_cancel,one_smul,jet_exp,jet_mul,tangent_jet,mul_zero,zero_add]
    rfl
  have e := (tangent (ι := ι)).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_cont (jet K Y) (jet X 0) (jet K Y)).intervalIntegrable (0:ℝ) 1
      (μ := MeasureTheory.volume))
  change (∫ s in (0 : ℝ)..1, tangent (bridge (jet K Y) (jet X 0) (jet K Y) s)) =
    tangent (duhamel (jet K Y) (jet X 0) (jet K Y)) at e
  rw [← e]
  simp [hb]

end AH.Records
