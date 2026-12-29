module

public import Pairing.ParcelFailure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Choosing all shadow parameters after the region volume and target cost -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

variable {d m R : ℕ} {q ν : ℝ}
local notation "Y" => dilate t U

theorem shadow_scales (R : ℕ) (hq : 0 < q) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ξ →
      4096 ≤ dilate t U ∧ (R:ℝ)*(65536/(dilate t U)^5) ≤ 1 ∧
      4*Real.exp 1/dilate t U ≤ q^2 := by
  have hh := (tendsto_pow_atTop (α := ℝ) (by decide : 5 ≠ 0)).const_div_atTop
    (65536:ℝ)
  have hv := hh.const_mul (R:ℝ)
  rw [mul_zero] at hv
  exact eventually_dilate (P := fun y => 4096 ≤ y ∧ (R:ℝ)*(65536/y^5) ≤ 1 ∧
    4*Real.exp 1/y ≤ q^2) ((eventually_ge_atTop _).and
      ((hv.eventually (ge_mem_nhds zero_lt_one)).and
        (((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).const_div_atTop (4*Real.exp 1)).eventually
          (ge_mem_nhds (by positivity)))))

variable (ht : 0 < t) (hU : 0 < U) (hy : 4096 ≤ dilate t U)
include ht hU hy

theorem shadow_time (hm : (side m:ℝ) ≤ β*scale t U) :
    128*(side m:ℝ)*Real.log Y ≤ β*U := by
  have h₁ : 1 ≤ Y := by linarith
  have h₀ : 0 < Y := zero_lt_one.trans_le h₁
  have h₂ : 256*Real.log Y ≤ Y^200 := by
    have hlog := (Real.log_le_sub_one_of_pos h₀).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ Y*Y := mul_le_mul (by linarith) hlog (Real.log_nonneg h₁) h₀.le
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h₁ (by decide)
  have he : β*scale t U*Y^200 = 2*(β*U) := by
    rw [show (200:ℕ) = 100*2 by rfl,pow_mul,dilate_spec ht hU,scale]
    field_simp
  have hh := mul_le_mul h₂ hm (Nat.cast_nonneg _) (by positivity)
  linarith only [hh,he]

theorem shadow_hopping (hd : d ≤ 3) : 512*(d:ℝ)*t*Y^16 ≤ U := by
  have h₁ : 1 ≤ Y := by linarith
  have h₀ : 0 < Y := zero_lt_one.trans_le h₁
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hh : 512*(d:ℝ)*Y^16 ≤ Y^100 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 512*(d:ℝ) ≤ Y)
      (by positivity : 0 ≤ Y^16)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  rw [dilate_spec ht hU,le_div_iff₀ ht] at hh
  linarith only [hh]

theorem shadow_mu (hd : d ≤ 3) (hd' : 1 ≤ d) (hn : 0 ≤ ν) (hv : ν ≤ 1) :
    chem d t U ν ≤ -U/2 ∧ |chem d t U ν + U/2| ≤ t := by
  have hh : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hl : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have h := small_parameters ht hU (dilate_spec ht hU) hn hv
    (by unfold degree; linarith only [hh,hy] : 48*degree d ≤ Y)
  refine ⟨?_,(le_mul_of_one_le_right (abs_nonneg _) h.1).trans h.2.2.2⟩
  unfold chem
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hv,hl]) (by unfold scale; positivity))
    (by norm_num))

end AH.Census.Group.Parcel
