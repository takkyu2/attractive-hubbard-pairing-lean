module

public import Pairing.Entropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The intensive free energy retains a positive fraction of the pair energy -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Walk Spectral

private theorem pay {β J E F V ν a p n : ℝ} (hβ : 0 < β) (hj : 0 < J)
    (hv : 0 < ν) (hV : 0 < V) (ha : a ≤ ν) (hn : 0 ≤ n / V) (hp : 0 ≤ p / V)
    (hd : 2 ≤ ν * (β * J))
    (hE : J * (p - (ν/2+a/4)*n) ≤ E)
    (hF : β*E - β*F ≤ 1027 * V / (1/ν) + (1/ν * p + 3/2 * n)) :
    (β*J) * (p/V/2 - 2*ν*(n/V)) - 1027*ν ≤ β*F/V := by
  have ht := mul_pos hβ hj
  have h1 : 1/ν ≤ β*J/2 := by rw [div_le_iff₀ hv]; linarith only [hd]
  rw [le_div_iff₀ hV,zero_mul] at hn hp
  rw [div_div_eq_mul_div,div_one] at hF
  field_simp
  linarith only [hF,mul_le_mul_of_nonneg_left hE hβ.le,
    mul_le_mul_of_nonneg_right h1 hp,
    mul_le_mul_of_nonneg_right hd hn,
    mul_le_mul_of_nonneg_right ha (mul_nonneg ht.le hn), hn]

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {t U ν β : ℝ} {L : ℕ} [NeZero L]
  (g : Grid δ L) (hs : Simple δ) (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
  (w : Window t U ν β) (hw : Real.sqrt (1/ν) ≤ L) (hb : 2 ≤ ν * (β * scale t U))
local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "V" => (Fintype.card X:ℝ)
local notation "A" => H δ t U m
local notation "n" => density δ t U m β
local notation "p" => perSite δ t U m β

include g hs hd w hw hb

theorem free_energy :
    (β*scale t U) * (p/2 - 2*ν*n) - 1027*ν ≤ β * pot A β / V := by
  have hc := w.cold hd
  have hv := w.hν
  have ht : 1 ≤ 1/ν := by rw [le_div_iff₀ hv]; linarith only [w.tiny]
  have hn := density_pos δ t U m β
  rw [density,avg_ev] at hn ⊢
  apply pay hc.hβ hc.Jpos hv (by positivity) (w.small_loss hd) hn.le
    (perSite_nonneg ..) hb (electronic_lower δ hs hc)
  exact (entropy_ineq δ (H_symm ..) hc.hβ (1/ν)).trans
    (add_le_add (reference_log g ht hw hd) (reference_cost δ hs hd w))

theorem sharp_budget : p ≤ 4 * ν * n + 1027 * ν^2 := by
  have hc := w.cold hd
  have hv := w.hν
  have ht := mul_pos hc.hβ hc.Jpos
  have e := (free_energy g hs hd w hw hb).trans
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.hβ.le
      (pot_vac δ t U m hc.hβ)) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ ht
  linarith only [e,mul_le_mul_of_nonneg_right hb hv.le]

end AH
