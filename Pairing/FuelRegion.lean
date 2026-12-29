module

public import Pairing.FuelTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Matching a realized bridge window to the physical density and the electronic counting boxes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Excess Sweep.Panel

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ q D H η E F G ε t T : ℝ} {ξ : I → ℤ}
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}

def baseDensity (I : Type) [Fintype I] (K ν : ℝ) :=
  if Fintype.card I = 2 then target K ν else ν

def occupancyCap (I : Type) [Fintype I] (K ν : ℝ) :=
  10^12*baseDensity I K ν * (4*((4*(4*cell K ν) : ℕ):ℝ))^Fintype.card I

def physicalFactor (K : ℝ) := (10:ℝ)^12 * 6 * (256*(K+1)^2)

variable {K v : ℝ}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "s₄" => (cell K ν:ℝ)
local notation "a₄" => ((w₄:ℕ):ℝ)
local notation "σ₄" => (v*a₄)
local notation "d₄" => (256*(K+1)^2)
local notation "c₄" => physicalFactor K

structure Coupled (K ν v : ℝ) (m : ℕ) : Prop where
  cold : Swarm.Small K ν
  pos : 0 < v
  large : 2 ≤ (m:ℝ)
  log : |Real.log (16*v)| ≤ m
  window : zone m (v*((4*(4*cell K ν) : ℕ):ℝ))

variable (h : Coupled K ν v m)
include h

theorem Coupled.scale : 0 < a₄ := by
  have := cell_four h.cold.hk h.cold.pos h.cold.one
  push_cast
  linarith

theorem Coupled.upper : ν*a₄^2 ≤ d₄ := by
  have hp := h.cold.pos
  have hk : 0 < K := by linarith only [h.cold.hk]
  have hs := Real.sqrt_pos.mpr hp
  have hc : s₄ < K/Real.sqrt ν+1 := Nat.ceil_lt_add_one (by positivity)
  have hh := (lt_div_iff₀ hs).mp (show s₄-1 < K/Real.sqrt ν by linarith only [hc])
  have ht : s₄ * Real.sqrt ν ≤ K+1 :=
    by linarith only [hh,Real.sqrt_le_one.mpr h.cold.one]
  have he := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,Real.sq_sqrt hp.le] at he
  push_cast
  linarith only [he]

theorem Coupled.log_bounds : x₀ ≤ logCell K ν ∧ logCell K ν ≤ 6*x₀ := by
  have hv := h.pos
  have hs : 0 < s₄ := by linarith only [cell_four h.cold.hk h.cold.pos h.cold.one]
  have he : Real.log σ₄ = Real.log (16*v) + logCell K ν := by
    rw [show σ₄ = (16*v)*s₄ by push_cast; ring,Real.log_mul (by positivity) hs.ne']
    rfl
  have hh := (Real.le_log_iff_exp_le h.window.positive).mpr h.window.1
  have hl := (Real.log_le_iff_le_exp h.window.positive).mpr h.window.2
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.log
  constructor <;> linarith only [hh,hl,he,h₁,h₂,h.large]

theorem Coupled.factor : 0 < c₄ := by
  have hk : 0 < K := by linarith only [h.cold.hk]
  unfold physicalFactor; positivity

theorem Coupled.density (I : Type) [Fintype I] :
    0 < baseDensity I K ν ∧
      10^12 * baseDensity I K ν ≤ c₄*fill I m/a₄^2 := by
  have hv := h.cold.pos
  have hu := h.upper
  have ht := h.log_bounds
  have hl : 0 < logCell K ν := by linarith only [ht.1,h.large]
  have hw := h.scale
  unfold baseDensity fill
  split
  · refine ⟨mul_pos hv hl,(le_div_iff₀ (by positivity : 0 < a₄^2)).mpr ?_⟩
    unfold target physicalFactor
    linarith only [mul_le_mul hu ht.2 hl.le (by positivity : 0 ≤ d₄)]
  refine ⟨hv,(le_div_iff₀ (by positivity : 0 < a₄^2)).mpr ?_⟩
  unfold physicalFactor
  linarith only [hu,show 0 ≤ d₄ by positivity]

theorem Coupled.capped (I : Type) [Fintype I] : 0 ≤ occupancyCap I K ν ∧
    occupancyCap I K ν ≤ (c₄*fill I m/a₄^2)*(4*a₄)^Fintype.card I := by
  have hh := h.density I
  unfold occupancyCap
  exact ⟨by have := hh.1; positivity,
    mul_le_mul_of_nonneg_right hh.2 (by positivity)⟩

end AH.Census.Group.Heat.Motion
