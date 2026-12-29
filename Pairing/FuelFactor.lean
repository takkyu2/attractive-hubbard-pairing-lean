module

public import Pairing.FuelRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # An explicit smoothed occupation price uniform in the outer width -/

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
local notation "x₀" => (m:ℝ)

def seedToll (I : Type) [Fintype I] (H η R y ν Δ : ℝ) :=
  ν*Δ+4*Fintype.card I*R+10*Fintype.card I*η*H+192*degree (Fintype.card I)/y^48

def markCost (I : Type) [Fintype I] (b : ℝ) :=
  (16384:ℝ)^Fintype.card I * (2:ℝ)^Fintype.card I * (2:ℝ)^Fintype.card I *
    Real.exp (b+b*(Fintype.card I:ℝ)/2)

def scanFactor (I : Type) [Fintype I] (b c : ℝ) := markCost I b * seedFactor I * c

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}
local notation "Z₆" => (w:ℝ)
local notation "F₆" => fill I m
local notation "r₆" => seedRate I m w c
local notation "Q₆" => seedToll I H η R y ν Δ
local notation "G₆" => price I a (Heat.bias Z₆)
local notation "G₇" => price I a' (Heat.bias Z₆)
local notation "P₆" => perSeed I H η R y ν Δ Z₆ r₆

theorem markCost_pos (I : Type) [Fintype I] (b : ℝ) : 0 < markCost I b := by
  unfold markCost; positivity

theorem scanFactor_pos (I : Type) [Fintype I] (b : ℝ) (hc : 0 < c) :
    0 < scanFactor I b c := mul_pos (mul_pos (markCost_pos _ _) (seedFactor_pos _)) hc

theorem markCost_bound (ht : Q₆ ≤ b) (hΔ : Δ+a+a' ≤ b*Z₆^2) :
    Real.exp Q₆ * frontPrice I Δ Z₆ * (G₆*G₇) ≤ markCost I b := by
  let f := 2*d₀*(Heat.bias Z₆)^2
  have hh := mul_le_mul_of_nonneg_right hΔ (by unfold f; positivity : 0 ≤ f)
  have hw := width_pos w
  have he : b*Z₆^2*f = b*d₀/2 := by unfold f Heat.bias; field_simp
  have h₀ : Q₆+Δ*f+(a*f+a'*f) ≤ b+b*d₀/2 := by linarith only [ht,hh,he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀)
    (by positivity : 0 ≤ (16384:ℝ)^d₁ * 2^d₁ * 2^d₁))
  apply le_of_eq
  rw [Real.exp_add,Real.exp_add,Real.exp_add,frontPrice,Heat.price,Heat.price]
  unfold f
  ring

theorem seed_cost (hm : 1 ≤ x₀) (hc : 0 < c) (ht : Q₆ ≤ b) (hΔ : Δ+a+a' ≤ b*Z₆^2) :
    P₆*(G₆*G₇) ≤ scanFactor I b c * F₆ / Z₆^2 := by
  rw [perSeed,mul_right_comm _ r₆]
  apply (mul_le_mul_of_nonneg_right (markCost_bound ht hΔ)
    (rate_pos (w := w) (I := I) hm hc).le).trans_eq
  rw [scanFactor,seedRate]
  ring

end AH.Census.Group.Heat.Motion
