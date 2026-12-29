module

public import Pairing.SpinMask
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # The chemical potential is the entire energy change inside a pinned subspace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
open GibbsTrace
variable {X I : Type} [Fintype X] {M : Sites X} {s : Bool} {x : X}

theorem compressed_hop (hm : (x,s) ∈ M) (r : Bool) (y z : X) (hyz : y ≠ z) :
    mask M * ((lower s x)ᵀ * ad (hop r y z) (lower s x)) * mask M = 0 := by
  by_cases hn : y ≠ x ∧ z ≠ x
  · rw [disjoint_lower _ _ hn.1 hn.2,mul_zero,mul_zero,zero_mul]
  have hq : sign r * (pin x y - pin x z) ≠ 0 := by
    by_cases hy : y = x
    · subst y
      cases r <;> norm_num [pin,sign,hyz.symm]
    have hz := not_not.mp fun ne => hn ⟨hy,ne⟩
    cases r <;> norm_num [pin,sign,hy,hz]
  have ha := spin_lower s x x
  have hb := spin_hop x r y z
  rw [ad,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul]
  have he : -(-(sign s * pin x x)) + (sign r * (pin x y - pin x z) + -(sign s * pin x x)) ≠ 0 := by
    rw [add_comm (sign r * _),← add_assoc,neg_add_cancel,zero_add]
    exact hq
  have he' : -(-(sign s * pin x x)) + (-(sign s * pin x x) + sign r * (pin x y - pin x z)) ≠ 0 := by
    rw [add_comm (-(sign s * pin x x))]
    exact he
  rw [mask_kill hm he (ha.transpose.mul (hb.mul ha)),mask_kill hm he' (ha.transpose.mul (ha.mul hb)),
    sub_self]

variable [Fintype I] [AddCommGroup X] {δ : I → X} (hs : Simple δ) (t U μ : ℝ)
include hs
theorem compressed_walk (hm : (x,s) ∈ M) :
    mask M * ((lower s x)ᵀ * ad (kinetic δ) (lower s x)) * mask M = 0 := by
  have he (a : Arc X I) : AH.dst δ a ≠ AH.src δ a := by
    rcases a with ⟨⟨y,i⟩,b⟩
    cases b <;> simp [AH.dst,AH.src,hs.nz]
  simp only [kinetic,ad_sum,ad_add,Finset.mul_sum,Finset.sum_mul,Matrix.mul_add,Matrix.add_mul,
    compressed_hop hm false _ _ (he _),compressed_hop hm true _ _ (he _),add_zero,sum_const_zero]

theorem compressed_ad (hm : (x,s) ∈ M) :
    mask M * ((lower s x)ᵀ * ad (H δ t U μ) (lower s x)) * mask M = μ • mask M := by
  rw [H,ad_sub,ad_sub,ad_smul,ad_smul,ad_smul,lower_double,lower_N,smul_zero,sub_zero,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,compressed_walk hs hm,mul_neg,neg_mul,lower_sq,
    smul_zero,smul_neg,sub_neg_eq_add,zero_add]
  rw [mul_assoc,pin_sing hm,mask_sq]

end AH.Wire
