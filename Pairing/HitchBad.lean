module

public import Pairing.HitchChoose
public import Pairing.PickMotion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Rare motion exceptions after summing over the whole observation region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)
local notation "σ₀" => σ^d₁

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

open Stopping
local notation "h₁" => Real.exp (-(60*x₀))
local notation "t₁" => ((24*σ^2+4*d₀)*h₁)

variable {p s π : ℝ}
local notation "v₉" => Real.exp (fourth m)
local notation "u₉" => Real.exp (-(fourth m))
local notation "t₉" => limitDensity I
local notation "g₉" => Real.exp (8*d₀)

theorem Broad.rare (h : Broad I m σ D) (hd : d₁ ≤ 3) (hm : 62 ≤ x₀) :
    Real.sqrt (t₁+t₁) ≤ Real.exp (-(24*x₀)) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hd' : d₀ ≤ 3 := by exact_mod_cast hd
  have hs := one_le_pow₀ h.window.big (n := 2)
  have hu : 72 ≤ Real.exp (2*x₀) := by linarith only [hm,Real.add_one_le_exp (2*x₀)]
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_right (le_trans (show
    24*σ^2+4*d₀+(24*σ^2+4*d₀) ≤ 72*σ^2 by linarith only [hd',hs])
    (mul_le_mul hu (pow_le_pow_left₀ h.window.positive.le h.window.2 _) (by positivity)
      (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq
  simp only [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_ofNat]
  ring_nf

theorem Broad.awkward (h : Broad I m σ D) (hd : d₁ ≤ 3) (hm : 62 ≤ x₀)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hc' : c*t₉*g₉*x₀^(k+1) ≤ v₉)
    (hs' : p*s ≤ c*x₀^k*σ₀) (hb : π*σ^2 ≤ t₉*fill I m) :
    p*(s*(π*(Real.sqrt (t₁+t₁)*g₉))) ≤ u₉ := by
  have ht := h.window.positive
  have he := limitDensity_pos I
  have hy := (pow_le_pow_right₀ h.window.big hd).trans
    (pow_le_pow_left₀ ht.le h.window.2 3)
  have hz : π ≤ t₉*x₀ := by
    by_cases hh : 0 ≤ π
    · exact (le_mul_of_one_le_right hh (one_le_pow₀ h.window.big)).trans (dilute_price h.unit hb)
    exact (le_of_not_ge hh).trans (by positivity)
  have hr := ((mul_le_mul_of_nonneg_left hz (mul_nonneg hp hs)).trans
    (mul_le_mul_of_nonneg_right hs' (by positivity)))
  rw [show p*(s*(π*(Real.sqrt (t₁+t₁)*g₉))) =
    p*s*π*(Real.sqrt (t₁+t₁)*g₉) by ring]
  apply (mul_le_mul hr (mul_le_mul_of_nonneg_right (h.rare hd hm)
    (Real.exp_pos _).le) (by positivity) (by positivity)).trans
  rw [show c*x₀^k*σ₀*(t₉*x₀)*(Real.exp (-(24*x₀))*g₉) =
    c*t₉*g₉*x₀^(k+1)*σ₀*Real.exp (-(24*x₀)) by rw [pow_succ]; ring]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hc' hy (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [fourth_le h.unit,hm]

end AH.Census.Group.Heat.Motion
