module

public import Pairing.CutPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Local density for the inhomogeneous grand canonical ensemble -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Spectral

private theorem local_absorb {ν M p n R V q : ℝ}
    (hv : 0 < ν) (hv' : ν ≤ 1) (hm : 1 ≤ M) (hq : 0 < q) (hp : 0 ≤ p) (hV : 0 ≤ V)
    (h1 : 1 ≤ 65536 * (ν*M) * q^2) (h2 : 8192 * (ν*M) * q^2 ≤ 1)
    (hr : R ≤ 24 * M)
    (he : p ≤ 2*ν*n + 42000*ν^2*V)
    (ha : n ≤ ν^2*V + 2*(V/q^2 + R*(2*q)^2*p)) :
    n ≤ 300000 * (ν*M)*V := by
  have h3 : V/q^2 ≤ 65536 * (ν*M)*V := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 hV]
  have h4 : R*(2*q)^2*(16*ν) ≤ 1 := by
    linarith only [h2,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ q^2*ν)]
  have h5 := mul_le_mul_of_nonneg_right h4 hp
  have h6 : ν^2*V ≤ ν*M*V := by
    apply mul_le_mul_of_nonneg_right _ hV
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hv'.trans hm) hv.le
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left ha hv.le,mul_le_mul_of_nonneg_left h3 hv.le,
    mul_le_mul_of_nonneg_left h6 hv.le,h5,he,mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ν^2*V),mul_nonneg (sq_nonneg ν) hV]

variable {X Y : Type} [Fintype X] [Fintype Y] {t U ν β M : ℝ}
  [AddCommGroup X] [AddCommGroup Y] {δ : Bool → X} {ε : Bool → Y}
  {η : Y → Dir Bool → ℝ} {f : Y → X} {w : Arc X Bool → ℝ} {L : ℕ} [NeZero L]
  (h : Region t U ν β) (hw : Flat ν w) (g : Grid ε L)
  (b : Fit δ ε f η) (hl : Real.sqrt (1/ν) ≤ L)
local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "V" => (Fintype.card Y:ℝ)
variable (hs : Simple δ) (ht : surface η ≤ 8*ν^2*(Fintype.card Y:ℝ))
  (hm : 1 ≤ M) (hc : cap L ≤ 24*M)
include h hw g b hl hs ht hm hc

theorem local_density : ev A β (number f) ≤ 300000 * (ν*M)*V := by
  have ha := electric_symm δ t U m hw.even
  have hv := h.hν
  have he := local_gradient h hw g b hl hs ht
  by_cases hu : 8192 * (ν*M) ≤ 1
  · obtain ⟨q,hq,hL,h1,h2⟩ := choose_width (.inl (rfl : 2 = 2)) hv hl hm hu
    have : NeZero q := ⟨by omega⟩
    have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    have hb := block_pin g ha β 1 b.inj hL
    simp only [state,transpose_one,Matrix.one_mul,ev_one ha,mul_one] at hb
    have hd : Fintype.card Bool = 2 := Fintype.card_bool
    conv_rhs at hb =>
      lhs; rhs; rw [hd]
    conv_rhs at hb =>
      rhs; lhs; rhs; rw [hd]
    apply local_absorb hv h.one hm hp (cost_nn ha β ε f) (by positivity)
      h1 h2 ((cap_mono Fintype.card_bool hL).trans hc) he
    rw [split_number,ev_add,ev_add]
    linarith only [hb,singles_le δ h hw f]
  have hu' : ev A β (number f) ≤ V*2 := by
    rw [number,ev_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun y _ => site_cap ha β (f y)
  apply hu'.trans
  rw [mul_comm V]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)

end AH.Block
