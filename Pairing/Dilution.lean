module

public import Pairing.Pin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Density bound from a single arbitrary embedded box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Spectral

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable {δ : I → X} {L w : ℕ} [NeZero L] [NeZero w]
variable (g : Grid δ L) (t U μ β : ℝ)

omit [NeZero L] in
theorem along_tile (i : I) (z : Torus I (2*w)) :
    ev (H δ t U μ) β (pairGrad (g.tile (z + axis (2*w) i)) (g.tile z)) ≤
      gradientCost δ t U μ β i := by
  rw [← avg_ev]
  rcases g.tile_edge z i with h|h|h
  · rw [h]
    simpa only [pairGrad,sub_self,transpose_zero,zero_mul,avg,mul_zero,trace_zero,zero_div]
      using (show 0 ≤ gradientCost δ t U μ β i from gradientCost_nonneg ..)
  · rw [h,pairGrad_symm,gradientCost_eq]
  rw [h,gradientCost_eq]

omit [NeZero L] in
theorem tile_budget (w : ℕ) [NeZero w] :
    (∑ i, ∑ z : Torus I (2*w),
      ev (H δ t U μ) β (pairGrad (g.tile (z + axis (2*w) i)) (g.tile z))) ≤
      (2*(w:ℝ))^(Fintype.card I) * perSite δ t U μ β := by
  apply (sum_le_sum fun i _ => sum_le_sum fun z _ => along_tile g t U μ β i z).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,torus_card,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (gradient_le ..) (by positivity)

include g in
omit [NeZero L] in
theorem box_estimate (hw : w ≤ L) :
    (w:ℝ)^Fintype.card I * G δ t U μ β 0 0 ≤
      1 + (w:ℝ)^Fintype.card I * resistance I (2*w) *
        ((2*(w:ℝ))^Fintype.card I * perSite δ t U μ β) := by
  have hu : Function.Injective (g.tile ∘ place (I := I) (w := w) (2*w)) := by
    simpa only [Function.comp_def,g.tile_place] using g.sites_inj hw
  have h := box_pin (H_symm δ t U μ) β _ _ hu
  have he (x : X) : ev (H δ t U μ) β (pair x x) = G δ t U μ β 0 0 := by
    rw [← avg_ev, ← show G δ t U μ β x x = avg δ t U μ β (pair x x) by rfl,G_origin,sub_self]
  have hc : Fintype.card (Box I w) = w^Fintype.card I := by simp [Box]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,hc,Nat.cast_pow] at h
  apply h.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (tile_budget g t U μ β w)
    (mul_nonneg (by positivity) (resistance_nonneg ..))) _

variable {t U β} {ν : ℝ}
local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "ρ" => density δ t U m β

include g in
omit [NeZero L] in
theorem density_box (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β)
    (hw : w ≤ L) :
    ρ ≤ 4 / (w:ℝ)^d + 4 * resistance I (2*w) * (2*(w:ℝ))^d * perSite δ t U m β := by
  have hp : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have he := (mul_le_mul_of_nonneg_left (on_site_lower δ hs.nz h 0)
    (pow_nonneg hp.le d)).trans (box_estimate g t U m β hw)
  field_simp
  linarith only [he]

omit [NeZero L] [NeZero w] in
theorem coarse_budget (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β)
    (hl : loss (Fintype.card I) t U ≤ ν) (hb : 1 ≤ ν * (β * scale t U)) :
    perSite δ t U m β ≤ 5 * ν := by
  have he := budget δ hs h
  have hp := mul_pos h.hβ h.Jpos
  have hn := density_pos δ t U m β
  have hc := density_lt_two δ t U m β
  have hd : Real.log 4 / (β * scale t U) ≤ 3 * ν := by
    rw [div_le_iff₀ hp]
    linarith only [hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [he,hd,mul_le_mul_of_nonneg_right hl hn.le,
    mul_le_mul_of_nonneg_left hc.le h.hν,h.hν]

include g in
omit [NeZero L] in
theorem dilute (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β)
    (hl : loss (Fintype.card I) t U ≤ ν) (hb : 1 ≤ ν * (β * scale t U))
    (hw : w ≤ L) {C : ℝ} (hc : resistance I (2*w) ≤ C) :
    ρ ≤ 4 / (w:ℝ)^d + 20 * C * (2*(w:ℝ))^d * ν := by
  have hn := perSite_nonneg δ t U m β
  have hr := resistance_nonneg I (2*w)
  have hv : 0 ≤ C := hr.trans hc
  apply (density_box g hs h hw).trans
  have he := coarse_budget hs h hl hb
  apply add_le_add_right
  calc
    _ ≤ 4 * C * (2*(w:ℝ))^d * (5*ν) := by gcongr
    _ = _ := by ring

end AH
