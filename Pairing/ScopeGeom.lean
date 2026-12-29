module

public import Pairing.ScopeFee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite menu at radius proportional to the diffusion scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "Θ" => ∑ b, u b
local notation "x₀" => (m:ℝ)

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

def netPitch (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) := ⌊runway I m σ⌋₊
def netRadius (I : Type) [Fintype I] (m : ℕ) (c : ℝ) := ⌈2*c*Real.exp (netLog I m)⌉₊

variable {Z : ℝ}
local notation "ω₅" => netLog I m
local notation "T₅" => allowance I m σ
local notation "ℓ₅" => netPitch I m σ
local notation "k₅" => netRadius I m c
local notation "k₆" => (2*k₅+1:ℕ)
local notation "e₅" => Real.exp ω₅

theorem radius_cap (hm : 1 ≤ x₀) (hc : 0 ≤ c) :
    (k₆:ℝ) ≤ (4*c+3)*e₅ := by
  have h₁ : (k₅:ℝ) < 2*c*e₅ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₂ : 1 ≤ e₅ := Real.one_le_exp (zero_le_one.trans (netLog_large hm))
  push_cast
  linarith only [h₁,h₂]

variable (h : Broad I m σ D)
include h

theorem Broad.pitch : 0 < ℓ₅ ∧ (ℓ₅:ℝ) ≤ Real.sqrt a₇ ∧ w₇ ≤ 2*(ℓ₅:ℝ) := by
  have hh := Nat.lt_floor_add_one w₇
  rw [Real.sqrt_sq h.pos.le,netPitch]
  exact ⟨(Nat.cast_pos (α := ℝ)).mp (by linarith only [hh,h.low]),Nat.floor_le h.pos.le,
    by linarith only [hh,h.low]⟩

theorem Broad.extend : σ ≤ e₅*w₇ := by
  unfold netLog runway
  split
  · exact (mul_div_cancel₀ _ (Real.exp_pos _).ne').symm.le
  exact h.window.2.trans (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ h.unit))

theorem Broad.cover (hc : 0 ≤ c) : c*σ ≤ (k₅:ℝ)*ℓ₅ := by
  refine (mul_le_mul_of_nonneg_left h.extend hc).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h.pitch.2.2 (by positivity : 0 ≤ c*e₅)).trans ?_
  rw [← mul_assoc,show c * e₅ * 2 = 2*c*e₅ by ring]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

variable {X J : Type} [Fintype J] [AddCommGroup X] {δ : I → X} [NeZero L]
    (g : Grid δ L) (z₀ : J → X) (v : J → Word B I)

theorem Broad.universal (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ)
    (hc : 0 ≤ c) (hz : Z ≤ c*σ)
    (he : priced g z₀ v Γ₇ d u a₇ k₅ ℓ₅ T₅) :
    cheap g z₀ v Γ₇ d u a₇ Z (permission I m σ) := by
  rw [← allowance_eq]
  exact priced.uniform g z₀ v (one_le_pow₀ (by linarith only [h.low] : 1 ≤ w₇)) hu ht
    h.pitch.1 h.pitch.2.1 (hz.trans (h.cover hc)) he

end AH.Census.Group.Heat.Motion
