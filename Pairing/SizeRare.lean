module

public import Pairing.SizeRun
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Motion failures before conditioning on the displacement -/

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

local notation "Γ₇" => regime I m σ
local notation "K₇" => threshold I
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)
local notation "δ₇" => Gauge.n Γ₇

theorem shell_nn (I : Type) [Fintype I] : 0 < shellCost I := by
  unfold shellCost; positivity

theorem rhythm_decay :
    rhythmCost I n m K₇ ≤ n*Real.exp (-(60*x₀)) := by
  have hs := shell_nn I
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : (shellCost I)^(2*m) = Real.exp ((2*x₀)*Real.log (shellCost I)) := by
    rw [← show ((2*m:ℕ):ℝ) = 2*x₀ by simp,Real.exp_nat_mul,Real.exp_log hs]
  rw [he,← Real.exp_add,Real.exp_le_exp,threshold]
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (Real.log (shellCost I)))
    (Nat.cast_nonneg (α := ℝ) m)]

theorem motion_decay (h : zone m σ) :
    training I Γ₇ ≤ 12*σ^2*Real.exp (-(60*x₀)) := by
  have he := mul_le_mul_of_nonneg_right (regime_short (I := I) (m := m) h.big)
    (Real.exp_pos (-(60*x₀))).le
  have hh : (Γ₇).hops - 8*d₀ = 60*x₀ := by simp [regime]
  rw [training,hh]
  exact (add_le_add he ((rhythm_decay (I := I) (m := m) (n := δ₇)).trans he)).trans_eq
    (by ring)

theorem motion_scaled (hd : d₁ ≤ 3) (h : zone m σ) :
    training I Γ₇ * σ₀ ≤ 12 * Real.exp (-x₀) := by
  have hs := h.positive
  refine (mul_le_mul_of_nonneg_right (motion_decay h) (pow_nonneg hs.le d₁)).trans ?_
  rw [show 12*σ^2*Real.exp (-(60*x₀))*σ₀ = 12*(σ^(2+d₁)*Real.exp (-(60*x₀))) by
    rw [pow_add]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hx := (pow_le_pow_right₀ h.big (show 2+d₁ ≤ 5 by omega)).trans
    (pow_le_pow_left₀ hs.le h.2 5)
  apply (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem Broad.early (h : Broad I m σ D) :
    tail I a₇ q₇ R₇ ≤ 2*d₀*Real.exp (-x₀) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2*d₀)
  have hh := h.pos
  have he : q₇*R₇-2*q₇^2*a₇ = x₀^2-2 := by field_simp
  rw [he,Real.exp_le_exp]
  nlinarith only [h.large]

end AH.Census.Group.Heat.Motion
