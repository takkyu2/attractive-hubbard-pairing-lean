module

public import Pairing.FuelPhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A physical choice of the bridge duration at fixed outer clocks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Excess Sweep.Panel

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ q D H η E F G ε t T : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}
local notation "F₆" => fill I m
local notation "Q₆" => seedToll I H η R y ν Δ

variable {K v : ℝ}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "a₄" => ((w₄:ℕ):ℝ)
local notation "σ₄" => (v*a₄)
local notation "c₄" => physicalFactor K
local notation "r₄" => seedRate I m w₄ c₄

def bandPrice (K : ℝ) := 8*(256*(K+1)^2)+2000

def relativeWidth (I : Type) [Fintype I] (K : ℝ) :=
  timeShare I (bandPrice K) (physicalFactor K)

theorem relative_pos (I : Type) [Fintype I] (hk : 10^25 ≤ K) :
    0 < relativeWidth I K := by
  have hk' : 0 < K := by linarith only [hk]
  apply timeShare_pos
  unfold physicalFactor
  positivity

theorem relative_le (I : Type) [Fintype I] (K : ℝ) : relativeWidth I K ≤ 1 := min_le_left ..

theorem operating_range (hd : d₁ = 2 ∨ d₁ = 3) (hk : 10^25 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ v : ℝ, 0 < v → v ≤ relativeWidth I K →
    ∀ D ε c x : ℝ, 0 ≤ D → 0 < ε → 0 ≤ c → 0 ≤ x → ∀ k : ℕ,
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      ∃ m, Coupled K ν v m ∧
        Roomy I k m (v*((4*(4*cell K ν):ℕ):ℝ)) D H ε c ∧ Scanning I m x := by
  obtain ⟨H,hH,hh⟩ := tube_width I
  exact ⟨H,hH,fun _ hv _ _ _ _ _ hD hε hc hx k =>
    physical_ready hd hk hv hD hh hε hc hx k⟩

variable (h : Coupled K ν v m)
include h

theorem Coupled.toll (hd : d₁ ≤ 3) (hR : R ≤ 8) (hm : η*H ≤ 1) (hy : 1 ≤ y)
    (hΔ : Δ ≤ 8*a₄^2) : Q₆ ≤ bandPrice K := by
  have hd' : d₀ ≤ 3 := by exact_mod_cast hd
  have h₁ := mul_le_mul_of_nonneg_left hΔ h.cold.pos.le
  have h₂ := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) d₁)
  have h₃ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) d₁)
  have he : 192*degree d₁/y^48 ≤ 192*degree d₁ :=
    div_le_self (by unfold degree; positivity) (one_le_pow₀ hy)
  unfold degree at he
  unfold seedToll bandPrice degree
  linarith only [h₁,h₂,h₃,hd',he,h.upper]

theorem Coupled.accept (hd : d₁ ≤ 3) (hv : v ≤ relativeWidth I K)
    (hR : R ≤ 8) (hm : η*H ≤ 1) (hy : 1 ≤ y)
    (hΔ : Δ ≤ 8*a₄^2) (ha : a+a' ≤ Δ) :
    perSeed I H η R y ν Δ a₄ r₄ *
        (price I a (Heat.bias a₄) * price I a' (Heat.bias a₄)) *
        σ₄^2 ≤ limitDensity I*F₆ := by
  apply h.pay hv (h.toll hd hR hm hy hΔ)
  have he : 16 ≤ bandPrice K := by unfold bandPrice; linarith only [sq_nonneg (K+1)]
  linarith only [hΔ,ha,mul_le_mul_of_nonneg_right he (sq_nonneg a₄)]

end AH.Census.Group.Heat.Motion
