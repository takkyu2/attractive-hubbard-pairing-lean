module

public import Pairing.Cold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Density-dependent estimates for the physical Peierls stiffness -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

def hopConst (d : ℕ) : ℝ := 16 + 96 * d
theorem hopConst_pos (d : ℕ) : 0 < hopConst d := by unfold hopConst; positivity

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {t U ν β : ℝ}
variable (δ : I → X) (hδ : ∀ i, δ i ≠ 0) (h : Cold (Fintype.card I) t U ν β)

local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "ρ" => density δ t U m β

include hδ h

theorem odd_density (x : X) :
    rms (H δ t U m) β (mismatch x) ≤ hopConst d * (t/U) * Real.sqrt ρ :=
  (rms_mismatch δ h.ht.le h.hU h.μle h.hβ x).trans (virtual_le δ hδ h)

theorem mismatch_density (x : X) :
    avg δ t U m β (mismatch x) ≤ (hopConst d * (t/U))^2 * ρ := by
  have he := pow_le_pow_left₀ (rms_nonneg ..) (odd_density δ hδ h x) 2
  rwa [rms_sq (H_symm ..),mismatch_t,mismatch_sq,← avg_ev,mul_pow,Real.sq_sqrt
    (density_pos ..).le] at he

theorem on_site_lower (x : X) : ρ/4 ≤ G δ t U m β x x := by
  have ht := h.ht
  have hU := h.hU
  have hn := density_pos δ t U m β
  have he : hopConst d * (t/U) ≤ 1/4 := by
    unfold hopConst
    field_simp
    nlinarith only [ht,h.small,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ht.le]
  have he' := pow_le_pow_left₀ (mul_nonneg (hopConst_pos _).le (by positivity)) he 2
  linarith only [(mismatch_density δ hδ h x).trans (mul_le_mul_of_nonneg_right he' hn.le),
    hn,density_decomposition δ t U m β x]

theorem hopping_density (s : Bool) {x y : X} (hxy : x ≠ y) :
    t * |avg δ t U m β (hop s x y)| ≤ hopConst d * scale t U * ρ := by
  have ha := H_symm δ t U m
  have ht := h.ht
  have hU := h.hU
  have hh := hopConst_pos d
  have hn := density_pos δ t U m β
  rw [avg_ev]
  have e := (odd_hop s hxy).estimate ha β
  rw [hop_t] at e
  apply (mul_le_mul_of_nonneg_left e ht.le).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (odd_density δ hδ h x)
    (add_le_add (rms_hop ..) (rms_hop ..)) (add_nonneg (rms_nonneg ..) (rms_nonneg ..))
    (by positivity)) ht.le).trans_eq ?_
  rw [← two_mul,mul_assoc (_ * _) (Real.sqrt _), mul_left_comm (Real.sqrt _),
    Real.mul_self_sqrt hn.le,scale]
  ring

theorem stiff_upper (i : I) {L : ℕ} (hL : 0 < L) :
    stiffness δ t U m β i L ≤ hopConst d * scale t U * ρ := by
  have hs (s : Bool) : t * (∑ x, avg δ t U m β (hop s (x+δ i) x)) ≤
      Fintype.card X * (hopConst d * scale t U * ρ) := by
    rw [Finset.mul_sum]
    have he (x : X) : x+δ i ≠ x := by simpa using hδ i
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun x _ =>
      (mul_le_mul_of_nonneg_left (le_abs_self _) h.ht.le).trans (hopping_density δ hδ h s (he x))
  apply (diamagnetic δ t U m β i false hL h.hβ).trans
  rw [dia_sum,div_le_iff₀ (by positivity)]
  linarith only [hs false,hs true]

end AH
