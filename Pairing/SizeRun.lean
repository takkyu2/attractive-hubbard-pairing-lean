module

public import Pairing.SizeGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial time and separation radii in dimensions two and three -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

local notation "Γ₇" => regime I m σ
local notation "M₇" => Real.exp (3*(m:ℝ))
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)

structure Broad (I : Type) [Fintype I] (m : ℕ) (σ D : ℝ) : Prop where
  window : zone m σ
  large : 2 ≤ (m:ℝ)
  length : (m:ℝ)^16 ≤ σ
  distance : (m:ℝ)^8 ≤ Real.exp (fourth m)
  width : D ≤ m
  ring : initialRing I ≤ Real.exp m
  small : D ≤ slowness I*σ
  tilt : 2*D ≤ Real.exp m

theorem zone.lower (h : zone m σ) : Real.exp x₀ ≤ σ :=
  (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])).trans h.1

theorem broad_scales (I : Type) [Fintype I] (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ σ, zone m σ → Broad I m σ D := by
  filter_upwards [nat_event 2,pow_event 1 16,nat_event D,exp_event (initialRing I),
    exp_event (D/slowness I),exp_event (2*D),fourth_event 1 8] with j hj hl hd hr hs ht hx
  intro y hy
  rw [one_mul] at hl hx
  refine ⟨hy,hj,hl.trans hy.lower,hx,hd,hr,?_,ht⟩
  rw [mul_comm]
  exact (div_le_iff₀ (slow_pos I)).mp (hs.trans hy.lower)

variable (h : Broad I m σ D)
include h

theorem Broad.unit : 1 ≤ x₀ := (by norm_num : (1:ℝ) ≤ 2).trans h.large

theorem Broad.positive : 0 < x₀ := zero_lt_one.trans_le h.unit

theorem Broad.run : x₀^8 ≤ w₇ ∧ w₇*x₀^8 ≤ σ := by
  have := h.positive
  have h₀ : x₀^8*x₀^8 ≤ σ := by rw [← pow_add]; exact h.length
  unfold runway
  split
  · refine ⟨(le_div_iff₀ (by positivity)).mpr
      (h.window.runway h.unit h.distance),?_⟩
    have := h.window.positive
    exact (mul_le_mul_of_nonneg_left h.distance (by positivity :
      0 ≤ σ/Real.exp (fourth m))).trans_eq (div_mul_cancel₀ _ (by positivity))
  exact ⟨le_rfl,h₀⟩

theorem Broad.low : 2 ≤ w₇ :=
  h.large.trans ((le_self_pow₀ h.unit (by norm_num : (8:ℕ) ≠ 0)).trans h.run.1)

theorem Broad.pos : 0 < w₇ := by linarith only [h.low]

theorem Broad.high : w₇ ≤ σ :=
  (le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.unit)).trans h.run.2

theorem Broad.radius : R₇*x₀^6 ≤ σ := by
  rw [mul_comm (x₀^2),mul_assoc,← pow_add]
  exact h.run.2

theorem Broad.center : a₇*D ≤ R₇*σ := by
  have hd : D ≤ x₀^2 := h.width.trans (le_self_pow₀ h.unit (by norm_num))
  rw [sq w₇,mul_assoc,mul_comm (x₀^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_comm w₇ D).le.trans (mul_le_mul hd h.high h.pos.le (sq_nonneg _))) h.pos.le

theorem Broad.bench (hd : d₁ = 2 ∨ d₁ = 3) (hD : 0 ≤ D)
    (hH : leak I H ≤ α₀/8) : Bench I Γ₇ M₇ a₇ R₇ σ H D q₇ := by
  have ha := h.pos
  have hh : 2 ≤ Real.exp x₀ := h.large.trans
    (by linarith only [Real.add_one_le_exp x₀])
  refine ⟨hd,h.window.big,hD,h.small,hH,?_,pow_le_pow_left₀ ha.le h.high _,by positivity,?_,
    h.center,regime_long,?_,threshold_nn I,?_,regime_unit,regime_gap,regime_fit h.ring,
    (Real.exp_pos _).le,h.window.ratio hh,?_⟩
  · nlinarith only [h.low]
  · exact (div_le_one ha).mpr (by linarith only [h.low])
  · simp only [regime]; positivity
  · exact Nat.cast_pos.mp h.positive
  rw [mul_right_comm]
  exact h.window.ratio h.tilt

end AH.Census.Group.Heat.Motion
