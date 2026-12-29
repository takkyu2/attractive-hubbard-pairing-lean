module

public import Pairing.Origin
public import Pairing.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variational dressing by virtual electronic hops

The error term is uniform in temperature and linear in the number of
sites. The lower (Gibbs) and upper (trial) estimates use the same pair
energy operator without discarding its repulsive part.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Rotation
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  (hs : Simple δ) (hd : Fintype.card I ≤ 3) {v : Ket X} (hv : Paired v)
  {l : ℝ} (hl : 0 ≤ l)

local notation "S" => generator δ
local notation "K" => kinetic δ
local notation "M" => defects X
local notation "V" => (Fintype.card X:ℝ)

include hs hd hv hl

theorem rotated_odd :
    bracket (turn δ v l) M ≤ 2 * bracket v (K*K) * l^2 +
      1400000000 * V * mass v * l^3 := by
  have e := third (obs_deriv δ v M) (obs_deriv δ v _) (obs_deriv δ v _)
    (obs_bound δ v (defects_bound δ hd)) hl
  have h0 : bracket v M = 0 := (bracket_congr v (C := 0)
    (by rw [hv.defects_zero,Matrix.zero_mul])).trans (bracket_zero _)
  rw [obs_zero,obs_zero,obs_zero,h0,defects_first δ hs hv,defects_second δ hs hv] at e
  apply e.trans
  have hn := mass_nonneg v
  linarith only [show 0 ≤ V * mass v * l^3 by positivity]

theorem rotated_kinetic :
    2 * bracket v (K*K) * l - 31000000 * V * mass v * l^2 ≤ bracket (turn δ v l) K := by
  have h (x : ℝ) : -(obs δ v (ad (ad K S) S) x) ≤ 62000000 * V * mass v := by
    have e := obs_bound δ v (kinetic_bound δ hd).neg x
    rw [obs,bracket,Matrix.mul_neg,Matrix.neg_mul,trace_neg] at e
    exact e
  have e := second (fun s => (obs_deriv δ v K s).neg) (fun s => (obs_deriv δ v _ s).neg) h hl
  simp only [Pi.neg_apply,obs_zero,kinetic_zero δ hs hv,
    ad_bracket δ hs hv (kinetic_symm δ).eq] at e
  unfold obs at e
  linarith only [e]

omit hs hv in
theorem rotated_number (u : Ket X) :
    bracket (turn δ u l) (N X) ≤ bracket u (N X) + 3200 * V * mass u * l := by
  have e := first (obs_deriv δ u (N X)) (obs_bound δ u (number_bound δ hd)) hl
  rw [obs_zero] at e
  exact e

omit hs hd hv hl in
private theorem combine {U d l ν Z P n a D T b : ℝ} (hu : 0 < U) (hl : 0 ≤ l)
    (hz : 0 ≤ Z) (hd : d ≤ 3) (hv : 0 ≤ ν) (hh : ν ≤ 4*d)
    (hD : D ≤ 2 * a * l^2 + 1400000000 * Z * l^3)
    (hT : 2 * a * l - 31000000 * Z * l^2 ≤ T)
    (hb : b ≤ n + 3200 * Z * l)
    (he : a + 2 * P = 4 * d * n) :
    U/2 * D - U*l*T + ((4*d-ν)*(2*U*l^2)/2)*b ≤
      (2*U*l^2) * (P - ν*(n/2) + 1000000000 * Z * l) := by
  have hc : 0 ≤ 4*d-ν := sub_nonneg.mpr hh
  have hd' : 4*d-ν ≤ 12 := by linarith only [hd,hv]
  have h0 : 0 ≤ U*Z*l^3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hD hu.le,
    mul_le_mul_of_nonneg_left hT (mul_nonneg hu.le hl),
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4*d-ν)*(2*U*l^2)),
    mul_le_mul_of_nonneg_right hd' h0,congrArg (fun x => x * (U*l^2)) he,h0]

omit hl in
theorem dressed_trial {t U ν β : ℝ} (ht : 0 < t) (hu : 0 < U)
    (hn : 0 ≤ ν) (hh : ν ≤ 4 * Fintype.card I) (hb : 0 < β) (h : 0 < mass v) :
    pot (H δ t U (chem (Fintype.card I) t U ν)) β * mass v ≤ scale t U *
      (bracket v (pairK δ) - ν * bracket v (double X) +
        1000000000 * (V * mass v) * (t/U)) := by
  let l := t/U
  have hl : 0 ≤ l := div_nonneg ht.le hu.le
  have hp : 0 < mass (turn δ v l) := (turn_mass δ v l).symm ▸ h
  have e := trial (turn δ v l) (H_symm δ t U (chem (Fintype.card I) t U ν)) hb hp
  rw [turn_mass] at e
  apply e.trans
  have hn' : bracket v (double X) = bracket v (N X) / 2 := by
    have h0 := bracket_congr v (B := M) (C := 0) (by rw [hv.defects_zero,Matrix.zero_mul])
    rw [defects_eq,bracket_sub,bracket_add,bracket_zero] at h0
    linarith only [h0]
  have hJ : scale t U = 2*U*l^2 := by unfold scale l; field_simp
  have ht' : t = U*l := by unfold l; field_simp
  have hd' : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hd
  rw [H_decomposition,bracket_add,bracket_sub,bracket_smul,bracket_smul,bracket_smul,hn',hJ]
  conv_lhs => lhs; rhs; lhs; rw [ht']
  apply combine (a := bracket v (K*K)) hu hl (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg v)) hd' hn hh
  · linarith only [rotated_odd δ hs hd hv hl]
  · linarith only [rotated_kinetic δ hs hd hv hl]
  · linarith only [rotated_number δ hd hl v]
  exact hv.kinetic_identity δ hs

end AH.Rotation
