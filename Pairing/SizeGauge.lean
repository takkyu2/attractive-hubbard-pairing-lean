module

public import Pairing.SizeRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmically many rings and a universal motion gauge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "S₀" => slowness I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

def threshold (I : Type) [Fintype I] := 60 + 2*|Real.log (shellCost I)|

def initialRing (I : Type) [Fintype I] :=
  max 1 ((8*threshold I+1+1)/slowness I)

def regime (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) : Gauge where
  n := ⌈4*σ^2⌉₊ + 1
  hops := 8*(Fintype.card I:ℝ) + 60*(m:ℝ)
  h j := initialRing I * Real.exp j
  m := m
  K := threshold I

def runway (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  if Fintype.card I = 2 then σ/Real.exp (fourth m) else (m:ℝ)^8

local notation "Γ₇" => regime I m σ
local notation "K₇" => threshold I
local notation "H₇" => initialRing I
local notation "M₇" => Real.exp (3*(m:ℝ))
local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "δ₇" => Gauge.n Γ₇

theorem threshold_nn (I : Type) [Fintype I] : 0 ≤ threshold I := by
  unfold threshold; positivity

theorem initial_big (I : Type) [Fintype I] : 1 ≤ initialRing I := le_max_left ..

theorem regime_long : 4*σ^2 < (δ₇:ℝ) := by
  simp only [regime,Nat.cast_add,Nat.cast_one]
  exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one

theorem regime_short (h : 1 ≤ σ) : (δ₇:ℝ) ≤ 6*σ^2 := by
  simp only [regime,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*σ^2 by positivity),one_le_pow₀ h (n := 2)]

theorem regime_init (j : ℕ) : H₇ ≤ (Γ₇).h j :=
  le_mul_of_one_le_right (zero_le_one.trans (initial_big I)) (Real.one_le_exp (by positivity))

theorem regime_unit (j : ℕ) : 1 ≤ (Γ₇).h j :=
  (initial_big I).trans (regime_init _)

theorem regime_gap (j : ℕ) : 2*(Γ₇).h j ≤ (Γ₇).h (j+1) := by
  have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hp := zero_lt_one.trans_le (initial_big I)
  simp only [regime,Nat.cast_add,Nat.cast_one,Real.exp_add]
  rw [mul_comm 2,← mul_assoc H₇]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem regime_fit (h : H₇ ≤ Real.exp x₀) (j : ℕ) (hj : j < 2*m) :
    (Γ₇).h j ≤ M₇ ∧ 8*(Γ₇).K+1+1 ≤ S₀*(Γ₇).h j := by
  constructor
  · refine (mul_le_mul_of_nonneg_right h (Real.exp_pos (j:ℝ)).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have he : (j:ℝ) < 2*x₀ := by exact_mod_cast hj
    linarith
  have he : (8*K₇+1+1)/S₀ ≤ (Γ₇).h j :=
    (le_max_right ..).trans (regime_init j)
  rw [mul_comm S₀]
  exact (div_le_iff₀ (slow_pos I)).mp he

theorem zone.ratio (h : zone m σ) (hc : c ≤ Real.exp x₀) :
    c * M₇ ≤ σ := by
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [← Real.exp_add,show x₀+3*x₀=4*x₀ by ring]
  exact h.1

end AH.Census.Group.Heat.Motion
