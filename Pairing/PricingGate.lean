module

public import Pairing.PricingScreen
public import Pairing.ParcelScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translate threshold prices to hopping and time mesh bounds -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}

variable {l₉ : ℕ}
local notation "e₀" => dilate t U

open Veil
variable {p : ℝ} {m j r : ℕ}
local notation "g₀" => Screening B M K H p q y
local notation "g₁" => Screening B M K H p q e₀
local notation "g₂" => (root e₀)

theorem Screening.large (a : g₀) : 4096 ≤ y := by
  have hp : 0 < y := by linarith only [a.within,a.floor]
  have h : 1 ≤ root y := by linarith only [a.floor]
  refine le_trans ?_ ((pow_le_pow_right₀ h (by decide : 2 ≤ 16)).trans_eq (root_eq hp))
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) a.floor 2
  linarith only [hh]

theorem Screening.hopping (a : g₁) (ht : 0 < t) (hU : 0 < U) (hd : d ≤ 3) :
    512*(d:ℝ)*t*g₂^16 ≤ U := by
  have hp : 0 < g₂ := by linarith only [a.floor]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le a.within 16)
    (by positivity : 0 ≤ 512*(d:ℝ)*t)).trans (Parcel.shadow_hopping ht hU a.large hd)

theorem Screening.time (a : g₁) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hm : (side m:ℝ) ≤ H*(β*scale t U)) :
    128*(side m:ℝ)*Real.log g₂ ≤ β*U := by
  have h₁ : 1 ≤ e₀ := by linarith only [a.large]
  have h₀ : 1 ≤ g₂ := by linarith only [a.floor]
  have h₂ : 256*H*Real.log g₂ ≤ e₀^200 := by
    have hlog := ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₀)).trans
      (sub_le_self _ zero_le_one)).trans a.within
    calc
      _ ≤ e₀*e₀ := mul_le_mul a.wide hlog (Real.log_nonneg h₀) (zero_le_one.trans h₁)
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h₁ (by decide)
  have he : β*scale t U*e₀^200 = 2*(β*U) := by
    rw [show (200:ℕ) = 100*2 by rfl,pow_mul,dilate_spec ht hU,scale]
    field_simp
  have hn := mul_le_mul_of_nonneg_right hm (Real.log_nonneg h₀)
  have hh := mul_le_mul_of_nonneg_left h₂ (by unfold scale; positivity : 0 ≤ β*scale t U)
  linarith only [hh,he,hn]

end AH.Census.Group.Pricing
