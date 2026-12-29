module

public import Pairing.OneSidedVisit
public import Pairing.ThroughLine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The same-time derivative costs a polynomial per pair of visible labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

local notation "Γ" => spatial g i
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "W₀" => envelope (length (m := m) g) b
local notation "W₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}
variable {x y : Label m X} {z : Coord m} {w : Point X I (side n)}
  {c d : Fin (side n)} {s s' : Stamp (side n) (width X I)} {p : X}
local notation "B" => spanTime X I
local notation "ℓ" => edgeMeasure (tail δ) t β k T
local notation "r₀" => edgeMeasure (head δ) t β k T
local notation "u₀" => (dt (side n)*(β*t))
local notation "𝒬" => (fun u : Point X I (side n) => ∑ w, r₀ x w * Q₀ w u)
local notation "a₀" => (β*t/(side m:ℝ))

omit [Fintype X] in
theorem time_rate (hb : 8 ≤ b) (x y : Label m X) :
    (2:ℝ)^rad (x.1-y.1) * W₁ x y ≤ (1/2:ℝ)^length g y x := by
  have hp : 4 ≤ b/2 := by linarith
  rw [length_swap g y x]
  let o := length g x y
  have ha := zero_lt_two.trans_le (show 2 ≤ b/2 by linarith)
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show rad (x.1-y.1) ≤ o from Nat.le_add_left _ _))
      (rate_upper ha o) (rate_pos ha o).le (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 4^o)
    (pow_le_pow_left₀ (by norm_num) hp o)) (by positivity : 0 ≤ (2:ℝ)^o)).trans_eq ?_
  rw [one_div,← inv_pow,← mul_pow]
  norm_num [o]

def visitPrice (l : ℕ) (K H : ℝ) := H+14*(side l:ℝ)*(K*(H*256))

local notation "Q₂" => (Q₀ * ((14*(side l:ℝ)) • Matrix.map Λ abs) * Q₀)
variable {D : ℝ}
local notation "K₀" => accessCost X a₀ A₉ D

variable (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
  (hd : Fintype.card I ≤ 3) (he : side n = side m*k) (hk : 0 < k)
  (hb : 8 ≤ b) (hD : 1 ≤ D) (ha : 1 ≤ β*t/(side m:ℝ))
  (hv : InverseBound g t U μ β b i k T A₉ valid₀) (hx : valid₀ x)
  (hy : Spaced k D y.1 T)

include ht hβ hμ hd he hk hb hD ha hv hx hy

set_option maxHeartbeats 650000 in
theorem two_visits (hy' : valid₀ y) :
    tension (ℓ y) (r₀ x) (Q₀ + Q₂) ≤ visitPrice l K₀ A₉ := by
  rw [tension_add,visitPrice]
  have hD' := zero_lt_one.trans_le hD
  have hp : 0 ≤ K₀ := by have := hv.nonneg; unfold accessCost; positivity
  have hh : 0 ≤ A₉ := hv.nonneg
  refine add_le_add (hv.basic_pair g (by linarith) hx _) ?_
  refine (through_line (M := Matrix.map Λ abs) (K := K₀) (R := r₀) (P :=
    fun z : Label m X => 2^rad (z.1-y.1)) (edgeMeasure_contact ht hβ _ _).nn
    ((Γ).lift_nn _ _ (M₀)⁻¹) (by positivity)
    (fun v => gate_line g ht hβ hμ hd he hk hb hD ha hv hx hy v)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (length_sum g hd y) hh)
  rw [Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hg := hv.lifted g (by linarith) z y (.inr hy') _ _ (.inr rfl) (.inl rfl)
  refine (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 2^rad (z.1-y.1))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (time_rate g hb z y) hh

end AH.Sweep.Beacon
