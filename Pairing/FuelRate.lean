module

public import Pairing.ScopeGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Funding all local measurement lists at the outer width -/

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

def seedFactor (I : Type) [Fintype I] :=
  let E := Real.exp (2*(Fintype.card I:ℝ))
  10^11*E + 2^Fintype.card I*(2*E*E)

def seedRate (I : Type) [Fintype I] (m w : ℕ) (c : ℝ) :=
  seedFactor I * (c * fill I m / (w:ℝ)^2)

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}
local notation "Z₆" => (w:ℝ)
local notation "W₆" => (4*Z₆)^d₁
local notation "U₆" => Heat.ratio I w (Heat.bias Z₆)
local notation "F₆" => fill I m
local notation "r₆" => seedRate I m w c
local notation "E₆" => Real.exp (2*d₀)
local notation "ρ₆" => (c*F₆/Z₆^2)

theorem seedFactor_pos (I : Type) [Fintype I] : 0 < seedFactor I := by
  unfold seedFactor; dsimp; positivity

theorem width_pos (w : ℕ) [NeZero w] : 0 < (w:ℝ) :=
  Nat.cast_pos.mpr (NeZero.pos w)

theorem rate_pos (hm : 1 ≤ x₀) (hc : 0 < c) : 0 < r₆ := by
  have := zero_lt_one.trans_le (fill_one (I := I) hm)
  have := width_pos w
  exact mul_pos (seedFactor_pos I) (by positivity)

theorem ratio_eq : U₆ = E₆ := by
  have := width_pos w
  unfold Heat.ratio Heat.bias
  congr 1
  field_simp
  ring

theorem rate_bulk (hm : 1 ≤ x₀) (hc : 0 < c) (hx : x ≤ ρ₆) :
    10^11*U₆*x ≤ r₆ := by
  have := zero_lt_one.trans_le (fill_one (I := I) hm)
  rw [ratio_eq]
  exact mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 10^11*E₆) |>.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem rate_local (hm : 1 ≤ x₀) (hc : 0 < c) (hb : b ≤ ρ₆*W₆) :
    2^d₁ * (2*U₆*(U₆*b/W₆)) ≤ r₆ := by
  have := zero_lt_one.trans_le (fill_one (I := I) hm)
  have := width_pos w
  have hw : 0 < W₆ := by positivity
  have hh := (div_le_iff₀ hw).mpr hb
  rw [ratio_eq,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    (by positivity : 0 ≤ 2*E₆)) (by positivity : 0 ≤ (2:ℝ)^d₁)).trans ?_
  rw [seedRate,seedFactor]
  rw [← mul_assoc (2*E₆),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
  [NeZero L] (g : Grid δ L) {U μ β θ : ℝ}

theorem funds_at_width (i : I) (hm : 1 ≤ x₀) (hc : 0 < c)
    (hx : x ≤ ρ₆) (hb : b ≤ ρ₆*W₆) (hb₀ : 0 ≤ b) (hw : 4*w ≤ L)
    (ht : θ ∈ Set.Icc (0:ℝ) (1/4)) (hU : 0 ≤ U) (hβ : 0 ≤ β)
    (hl : Supply.Estimate g w x t U μ β) :
    ∀ᶠ n in atTop, fundedLists g t U μ β i w (Heat.bias Z₆) r₆ θ b n := by
  have hw' : 1 ≤ Z₆ := by exact_mod_cast (NeZero.one_le : 1 ≤ w)
  exact fund_all g i hw (by unfold Heat.bias; positivity)
    ((div_le_one (by positivity : 0 < 2*Z₆)).mpr (by linarith only [hw']))
    hb₀ ht hU hβ hl (rate_pos hm hc) (rate_bulk hm hc hx) (rate_local hm hc hb)

end AH.Census.Group.Heat.Motion
