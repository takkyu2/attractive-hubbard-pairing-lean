module

public import Pairing.SizePay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A nonvanishing contact budget with vanishing individual losses -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
local notation "α₀" => floorMass I
local notation "J₀" => (Fintype.card (Option (Dir I)):ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "σ₀" => σ^d₁

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)

variable {j k : ℕ}
local notation "π₇" => (16:ℝ)^d₁
local notation "Y₇" => divisor I Γ₇
local notation "c₇" => costTest I Γ₇ a₇ R₇ σ q₇
local notation "p₇" => penaltyPair I Γ₇ a₇ R₇ q₇ (σ/2) T

def quota (I : Type) [Fintype I] :=
  floorMass I/(64*Fintype.card (Option (Dir I))*16^Fintype.card I)

def permission (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  quota I * divisor I (regime I m σ)

theorem quota_pos (I : Type) [Fintype I] : 0 < quota I := by
  unfold quota
  exact div_pos (floor_pos I) (by positivity)

theorem Broad.permit (h : Broad I m σ D) :
    2*(J₀*permission I m σ/Y₇)*π₇ = α₀/32 := by
  have h₁ := h.divisor_pos
  have h₂ : 0 < J₀ := by positivity
  rw [permission,quota]
  field_simp
  ring

theorem expire : Tendsto (fun m : ℕ => Real.exp (-(m:ℝ))) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem reserve_zero : Tendsto (reservePrice I) atTop (𝓝 0) := by
  have h := (expire.const_mul 24).add (((expire.const_mul (2*d₀)).const_mul 2).mul_const π₇)
  unfold reservePrice
  simpa only [mul_zero,zero_mul,zero_add] using h

theorem solo_zero : Tendsto (soloPrice I k) atTop (𝓝 0) := by
  have h := (((expire.const_mul (2*d₀)).add
    ((smallFee_zero I).const_mul ((k:ℝ)*J₀))).const_mul 2).mul_const π₇
  unfold soloPrice
  simpa only [mul_zero,zero_mul,zero_add] using h

theorem Broad.price (h : Broad I m σ D) (hd : d₁ ≤ 3)
    (hc : reservePrice I m ≤ α₀/32)
    (he : delay I m σ j * η ≤ α₀/32) :
    c₇ (permission I m σ) η j ≤ α₀/8/σ₀ := by
  have h₁ := h.collective (E := permission I m σ) (η := η) (j := j) hd
  rw [h.permit] at h₁
  rw [le_div_iff₀ (pow_pos h.window.positive _)]
  linarith only [h₁,hc,he,floor_pos I]

theorem Broad.discount (h : Broad I m σ D)
    (ht : T ≤ 4*σ^2) (hc : soloPrice I k m ≤ ε/2)
    (he : delay I m σ k * η ≤ ε/2) (hε : 0 ≤ ε) :
    max (p₇ η k) 0 ≤ ε/σ₀ := by
  have hs := pow_pos h.window.positive d₁
  refine max_le ((le_div_iff₀ hs).mpr ?_) (div_nonneg hε hs.le)
  exact (h.individual ht).trans ((add_le_add hc he).trans_eq (add_halves _))

theorem mesh_extra (hs : 0 < σ) (hε : 0 < ε) (I : Type) [Fintype I] (m k : ℕ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η ≤ η₀ → ∀ j ≤ k, delay I m σ j * η ≤ ε := by
  have hh := delay_nn (I := I) (m := m) (j := k) hs
  refine ⟨ε/(1+delay I m σ k),by positivity,?_⟩
  intro η hη hη' j hj
  have he := (le_div_iff₀ (by positivity)).mp hη'
  refine (mul_le_mul_of_nonneg_right (delay_le hj hs) hη).trans ?_
  linarith only [he,hη]

end AH.Census.Group.Heat.Motion
