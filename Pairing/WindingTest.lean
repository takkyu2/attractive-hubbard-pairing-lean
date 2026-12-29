module

public import Pairing.CurrentReadout
public import Pairing.MeterLevel
public import Pairing.SightRoute
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse bounds and the buffer cost under the recorded threshold convention -/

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

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "Y" => dilate t U

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}

local notation "σ₀" => allowance t β Y m a

variable {D p : ℝ}

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rate_shortcut {j r : ℕ} (hb : 256 ≤ b) (hr : j ≤ r+2) :
    rate b r ≤ b^16 * rate b j := by
  have h₁ : 1 ≤ b := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hc : (j:ℝ)+1 ≤ 3*((r:ℝ)+1) := by
    have h : (j:ℝ) ≤ r + 2 := by exact_mod_cast hr
    linarith
  have hn : (3:ℝ)^8 ≤ b^14 := (by norm_num : (3:ℝ)^8 ≤ 256^2).trans
    ((pow_le_pow_left₀ (by norm_num) hb _).trans (pow_le_pow_right₀ h₁ (by decide)))
  unfold rate
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ b^(r+2) * (3*((r:ℝ)+1))^8 := by gcongr
    _ ≤ b^(r+2) * (b^14 * ((r:ℝ)+1)^8) := by rw [mul_pow]; gcongr
    _ = _ := by rw [pow_add]; ring

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem route_two {Ω : Type} {d : Ω → Ω → ℕ} {v : Bool → Ω}
    (hd : Geometry d) (hv : d (v true) (v false) ≤ 2) (x y : Ω) :
    d x y ≤ Veil.route d v x y + 2 := by
  have h₀ := hd.tri x (v false) y
  have h₁ := hd.tri x (v true) y
  have h₂ := hd.tri (v false) (v true) y
  have h₃ := hd.tri (v true) (v false) y
  rw [hd.swap (v false) (v true)] at h₂
  unfold Veil.route Veil.port
  rw [hd.swap y (v true),hd.swap y (v false)]
  omega

theorem recorded_bound {v : Bool → Label m X} (hm : (M₀).det ≠ 0)
    (hb : 256 ≤ b) (hyb : b^16 = Y) (hv : length g (v true) (v false) ≤ 2) :
    InverseBound (m := m) g t U μ β b i k T (8*boosted t β Y m*Y)
      (LitAt δ t β b Y k (Veil.route (length g) v) T M₀) := by
  have h₀ : 0 < b := by linarith
  have hy : 0 < Y := Real.exp_pos _
  have he := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (boosted_pos t β hy m).le
  refine ⟨hm,?_,mul_nonneg he hy.le⟩
  intro x y hx f h hf hh
  refine (LitAt.pair (port_geometry v (geometry g)) h₀ hy hx f h hf hh).trans ?_
  rw [mul_assoc (8 * _) Y]
  apply mul_le_mul_of_nonneg_left _ he
  rw [← hyb]
  exact rate_shortcut hb (route_two (geometry g) hv x y)

omit [AddCommGroup X] [Fintype X] [Fintype I] in
theorem recorded_budget (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hy : 1024 ≤ Y)
    (hc : β*scale t U/(side m:ℝ) ≤ Y) (ha : 300 ≤ a) :
    2*(σ₀*(8*boosted t β Y m*Y)*131072^2) ≤ 1 := by
  have h₁ : 1 ≤ Y := by linarith
  have h₀ : 0 < Y := zero_lt_one.trans_le h₁
  have hp := (paid t β (m := m) ha hy (by positivity) (exchange_cost ht hU hβ hc)).2.1
  have hd : 4*131072*(Y^161) ≤ Y^800 := by
    have h₂ : 4*131072 ≤ Y^3 := (by norm_num : (4:ℝ)*131072 ≤ 1024^3).trans
      (pow_le_pow_left₀ (by norm_num) hy _)
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Y^161)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ 4*131072*Y^161 by positivity)
  rw [div_mul_eq_mul_div,one_mul] at hh
  have hw := hh.trans ((div_le_one (by positivity)).mpr hd)
  rw [pow_succ Y 160] at hw
  unfold boosted
  linarith only [hw]

omit [Fintype X] in
theorem route_single {v : Bool → Label m X} (hv : v true = v false) :
    Veil.route (length g) v = length g := by
  funext x y
  unfold Veil.route Veil.port
  rw [hv,min_self,min_self,(geometry g).swap y (v false)]
  exact min_eq_left ((geometry g).tri _ _ _)

end AH.Sweep.Beacon
