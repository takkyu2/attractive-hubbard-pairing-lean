module

public import Pairing.Patch
public import Pairing.PatchSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Second moments on translated physical subboxes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Spectral

variable {X : Type} [Fintype X] {A : Op X}

theorem grad_cap (ha : A.IsSymm) (β : ℝ) (x y : X) :
    ev A β (pairGrad x y) ≤ 4 := by
  have h := ev_square_bound ha ((b_bound x).sub (b_bound y)) (by norm_num) β
  norm_num at h
  exact h

def momentOp {Y : Type} [Fintype Y] (f : Y → X) := count f * count f

section
variable {I J Y : Type} [AddCommGroup X] [Fintype I] [Fintype J] [Fintype Y]
  [AddCommGroup Y] (δ : I → X) (t U μ β : ℝ)

theorem avg_grad_cap (x y : X) : avg δ t U μ β (pairGrad x y) ≤ 4 := by
  rw [avg_ev]; exact grad_cap (H_symm ..) β x y

theorem moment_avg {ε : J → Y} {L : ℕ} [NeZero L] (g : Grid ε L)
    (hj : Fintype.card J = 2) {f : Y → X} (hf : Function.Injective f) :
    avg δ t U μ β (momentOp f) ≤ 1 + 64 * cap L * Fintype.card Y *
      avg δ t U μ β (cost ε f) := by
  rw [avg_ev,avg_ev]
  exact moment g hj hf (H_symm δ t U μ) β
end

variable {n l : ℕ} {t U ν β K : ℝ}

theorem patch_gradient (x : Plane n) (l : ℕ) (t U μ β : ℝ) :
    avg (square n) t U μ β (cost (square l) (patch l x)) ≤
      (side l:ℝ)^2 * perSite (square n) t U μ β + 16 * side l := by
  let f := patch l x
  let c := gradientCost (square n) t U μ β
  have he (i : Bool) (u : Plane l) : avg (square n) t U μ β (pairGrad (f u) (f (u+square l i))) ≤
      c i + 4 * seam u (i,false) := by
    rcases lt_or_ge (seam u (i,false)) 1 with h|h
    · unfold f
      rw [← forward_patch x u i h,gradientCost_eq]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (seam_nn ..))
    apply (avg_grad_cap (square n) t U μ β (f u) (f (u+square l i))).trans
    have h0 : 0 ≤ c i := gradientCost_nonneg ..
    linarith only [h0,h]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun u _ => he i u
  simp only [cost,avg_sum]
  apply h.trans
  simp only [sum_add_distrib,← Finset.mul_sum,seam_sum,sum_const,card_univ,card_plane,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he' : (∑ i, c i) ≤ perSite (square n) t U μ β := gradient_le ..
  linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg (side l:ℝ))]

variable (h : Region t U ν β) (hk : 4 ≤ K) (hw : width0 K ν ≤ side n)
local notation "m" => chem 2 t U ν
local notation "w" => (width0 K ν:ℝ)
local notation "l₀" => index K ν
local notation "ρ" => target K ν
local notation "H₀" => avg (square n) t U m β
include h hk hw

theorem patch_energy (x : Plane n) :
    H₀ (cost (square l₀) (patch l₀ x)) ≤ 2200000 * ν * ρ * w^2 := by
  have hv := h.hν
  have hr : Real.sqrt (1/ν) ≤ side n :=
    (width_thermal hv h.one hk).trans (by exact_mod_cast hw)
  have hp := sharp_budget (plane n) (simple_square n) (.inl Fintype.card_bool) h.window hr h.two
  rw [Fintype.card_bool] at hp
  have hn := planar_density_upper n h.window hr h.two hk
  have hρ : ν ≤ ρ := by
    unfold target
    linarith only [mul_le_mul_of_nonneg_left (one_le_logCell hk hv h.one) hv.le]
  have e : perSite (square n) t U m β ≤ 2102000 * ν * ρ := by
    linarith only [hp,mul_le_mul_of_nonneg_left hn hv.le,
      mul_le_mul_of_nonneg_left hρ hv.le,sq_nonneg ν]
  apply (patch_gradient x l₀ t U m β).trans
  change w^2 * perSite (square n) t U m β + 16 * w ≤ _
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg w),
    mul_le_mul_of_nonneg_left (width_pressure hv h.one hk) (by positivity : 0 ≤ w),
    show 0 ≤ w by positivity]

theorem patch_moment (x : Plane n) :
    H₀ (momentOp (patch l₀ x)) ≤
      (100000 * ρ * w^2)^2 := by
  have hv := h.hν
  have hm := one_le_logCell hk hv h.one
  have hp := zero_lt_one.trans_le hm
  have hn : 0 < ρ := mul_pos hv hp
  have he := moment_avg (square n) t U m β (plane l₀) Fintype.card_bool (patch_inj hw x)
  apply he.trans
  rw [card_plane,Nat.cast_pow]
  change 1 + 64 * cap (width0 K ν) * w^2 * _ ≤ _
  have : NeZero (width0 K ν) := by unfold width0; infer_instance
  have ha := width_cap hv h.one hk
  have h1 := pow_le_pow_left₀ zero_le_one (width_particles hv h.one hk) 2
  have h2 := mul_le_mul_of_nonneg_left (patch_energy h hk hw x)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (cap_pos (width0 K ν)).le) (sq_nonneg w))
  have h3 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ν * ρ * w^4)
  unfold target at *
  linarith only [h1,h2,h3]

end AH.Block
