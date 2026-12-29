module

public import Pairing.FixedReading
public import Pairing.ThinSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical densities absorb all polynomial choices of translated boxes up to degree twelve -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records Census.Group GibbsTrace Panel Veil QXY.Ray Filter Topology Function Spectral

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {N n m w L j r : ℕ} {δ : I → X} {t U μ β ρ p a H : ℝ} {i : I}
    {d : C → C → ℕ} {S : Finset C}

open Swarm Census.Face
variable [NeZero w] {g : Grid δ L} {U₀ : C → Finset X}
    {b : Bin n} {a₀ : Fin (side n)} {V : Finset X}

open Thinning Census.Group.Heat.Motion
variable {K ν E : ℝ}
local notation "s₄" => (cell K ν:ℝ)
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "d₄" => Fintype.card I
local notation "ρ₄" => baseDensity I K ν
local notation "M₄" => (E*s₄^12)
local notation "J₄" => Real.exp (-(ρ₄*(4*(w₄:ℝ))^d₄)/10^20)

theorem stock_price (hk : Small K ν) (hd : d₄ = 2 ∨ d₄ = 3) (he : 0 ≤ E)
    (hs : 16*E ≤ p^(r+1)*s₄) :
    M₄*(2*8*J₄) ≤ p^(r+1) := by
  have hl := one_le_logCell hk.hk hk.pos hk.one
  have h₁ : 0 < s₄ := by linarith only [cell_four hk.hk hk.pos hk.one]
  have ht : J₄ ≤ (s₄^13)⁻¹ := by
    have hx : (s₄^13)⁻¹ = Real.exp (-(13*logCell K ν)) := by
      rw [Real.exp_neg,logCell,show (13:ℝ) = ((13:ℕ):ℝ) by norm_num,← Real.log_pow,Real.exp_log (by positivity)]
    rw [hx,Real.exp_le_exp,neg_div,← pool_eq]
    linarith only [pool_slack hk hd,hl]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2*8))
      (by positivity : 0 ≤ M₄)) ?_
  rw [show M₄*(2*8*(s₄^13)⁻¹) = 16*E/s₄ by field_simp; ring]
  exact (div_le_iff₀ h₁).mpr hs

theorem stock_window (hK : 10^25 ≤ K) (hp : 0 < p) (E : ℝ) (r : ℕ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → Small K ν ∧
      16*E ≤ p^(r+1)*(cell K ν:ℝ) := by
  obtain ⟨ν₀,hν,hw⟩ := beyond_cell hK (16*(16*E/p^(r+1)))
  refine ⟨ν₀,hν,fun ν h₁ h₂ => ?_⟩
  obtain ⟨h,he⟩ := hw ν h₁ h₂
  refine ⟨h,?_⟩
  rw [mul_comm (p^(r+1)),← div_le_iff₀ (by positivity)]
  push_cast at he
  linarith only [he]

end AH.Sweep.Beacon
