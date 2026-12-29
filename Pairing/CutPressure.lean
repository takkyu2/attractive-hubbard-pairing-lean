module

public import Pairing.CutSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Local pressure and pair gradient under a weak tilt -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Spectral Walk

variable {X Y : Type} [Fintype X] [Fintype Y] {t U ν β : ℝ}

private theorem pressure_algebra {J p n V e D M : ℝ}
    (hv : 0 < ν) (hb : 0 < β) (hc : 2 ≤ ν*(β*J)) (hV : 0 ≤ V)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hd : D ≤ n) (hm : M ≤ ν^2*V)
    (he : β*e ≤ 1027*V/(1/ν) + (1/ν*p + D + 1/ν*M)) :
    e ≤ J * (p/2 + ν*n/2 + 514*ν^2*V) := by
  have h0 : 0 ≤ p + ν*n + 1028*ν^2*V := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hv hb)
  have he' := mul_le_mul_of_nonneg_left he hv.le
  rw [show ν * (1027*V/(1/ν)+(1/ν*p + D + 1/ν*M)) =
    1027*ν^2*V + p + ν*D + M by field_simp; ring] at he'
  linarith only [he',hm,mul_le_mul_of_nonneg_left hd hv.le,
    mul_le_mul_of_nonneg_right hc h0]

variable [AddCommGroup X] [AddCommGroup Y] {δ : Bool → X} {ε : Bool → Y}
  {η : Y → Dir Bool → ℝ} {f : Y → X} {w : Arc X Bool → ℝ} {L : ℕ} [NeZero L]
  (h : Region t U ν β) (hw : Flat ν w) (g : Grid ε L)
  (b : Fit δ ε f η) (hl : Real.sqrt (1/ν) ≤ L)
local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "J" => scale t U
local notation "V" => (Fintype.card Y:ℝ)
include h hw g b hl

theorem local_pressure :
    U/2 * ev A β (singles f) - t * ev A β (removed δ w f) +
      (4*d-ν)*J/2 * ev A β (number f) ≤
    J * (ev A β (cost ε f)/2 + ν*ev A β (number f)/2 + 514*ν^2*V) := by
  have ha := electric_symm δ t U m hw.even
  have ht : 1 ≤ 1/ν := (le_div_iff₀ h.hν).mpr (by simpa using h.one)
  have e := remove_bound b.inj δ w t U ν β ε (1/ν) ha
  have hd : ev A β (count f) ≤ ev A β (number f) := by
    rw [split_number,ev_add,ev_add]
    linarith only [count_nn ha β f,singles_nn ha β f]
  exact pressure_algebra h.hν (cold2 h).hβ h.two (by positivity)
    (cost_nn ha β ε f) (number_nn ha β f) hd (singles_le δ h hw f)
    (e.trans (add_le_add (reference_log g ht hl (.inl Fintype.card_bool)) le_rfl))

variable (hs : Simple δ) (ht : surface η ≤ 8*ν^2*(Fintype.card Y:ℝ))
include hs ht

theorem local_gradient :
    ev A β (cost ε f) ≤ 2*ν*ev A β (number f) + 42000*ν^2*V := by
  have e := (block_lower hs b h hw).trans (local_pressure h hw g b hl)
  have e' := le_of_mul_le_mul_left e (Jpos h)
  linarith only [e',ht,mul_nonneg (sq_nonneg ν) (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]

theorem local_energy :
    U/2 * ev A β (singles f) - t * ev A β (removed δ w f) ≤
      J * (2*ν*ev A β (number f) + 22000*ν^2*V) := by
  have ha := electric_symm δ t U m hw.even
  have hn := number_nn ha β f
  have he := local_gradient h hw g b hl hs ht
  have hv : 0 ≤ (4*(d:ℝ)-ν) := by norm_num; linarith only [h.one]
  have hj := Jpos h
  have hp := local_pressure h hw g b hl
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg hv hj.le)
    (by norm_num)) hn)) (hp.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hj.le
  linarith only [he,mul_nonneg h.hν.le hn,mul_nonneg (sq_nonneg ν)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]

end AH.Block
