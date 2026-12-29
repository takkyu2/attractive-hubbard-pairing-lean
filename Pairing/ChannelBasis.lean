module

public import Pairing.ReferenceWeights
public import Pairing.Kraus
import Mathlib.Tactic.Linarith

/-! # Summing the thermal transition inequalities in the reference eigenbasis -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Tensor Kraus

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {C : Columns ι κ} {T : SqR ι} {R : SqR κ} (s : Spectrum R) (hi : Cᵀ*C = 1)
  (ht : T.IsSymm) (β : ℝ)
local notation "V" => right ι κ s.frameᵀ * C

include hi
omit [Nonempty ι] [Nonempty κ] in
theorem channel_cost (D : SqR ι) :
    ∑ k, ev T β ((part V k)ᵀ * ad D (part V k)) =
      ev T β (Cᵀ * left ι κ D * C) - ev T β D := by
  have hc := rotate_unit hi s.iso
  simp only [ad,Matrix.mul_sub,← Matrix.mul_assoc,ev_sub,sum_sub_distrib]
  rw [← ev_sum,← ev_sum,← left_sum,rotate_left C s.iso,← Matrix.sum_mul,normalize hc,one_mul]

include ht
omit [Nonempty κ] in
theorem channel_charge :
    ∑ k, (1-s.charge k)*ev T β ((part V k)ᵀ * part V k) =
      1-Real.log (total R 1)-ev T β (Cᵀ * right ι κ R * C) := by
  have hc := rotate_unit hi s.iso
  have h (k : κ) : 1-s.charge k = 1-Real.log (total R 1)-s.levels k := by
    rw [Spectrum.charge]; abel
  simp only [h,sub_mul,sum_sub_distrib,← Finset.mul_sum]
  simp_rw [← ev_smul T β (s.levels _)]
  rw [← ev_sum,← ev_sum,normalize hc,ev_one ht,mul_one,mul_one,← Kraus.diag_sum,rotate_right,s.spectral.symm]

theorem channel_return (h : R.IsSymm) :
    ∑ k, Real.exp (-s.charge k)*ev T β (part V k * (part V k)ᵀ) ≤ 1 := by
  have hc := rotate_unit hi s.iso
  exact (sum_le_sum fun k _ => mul_le_of_le_one_right (Real.exp_pos _).le
    (backward hc ht β k)).trans_eq (s.charge_sum h)

end AH.Effective
