module

public import Pairing.CutDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The local kinetic energy is of order J times the local particle number -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Spectral
variable {X Y : Type} [Fintype X] [Fintype Y] {t U ν β M : ℝ} {B : Op X}

private theorem young_cost (hU : 0 < U) (t r s : ℝ) :
    t * (r*s) ≤ U/128*r^2 + 16*scale t U*s^2 := by
  unfold scale
  field_simp
  linarith only [sq_nonneg (U*r-64*t*s)]

theorem young_hop (ha : B.IsSymm) (β : ℝ) (ht : 0 < t) (hU : 0 < U)
    {x y : X} (e : x ≠ y) (s : Bool) :
    t * |ev B β (hop s x y)| ≤ U/64*ev B β (mismatch x) +
      16*scale t U*(ev B β (num s x) + ev B β (num s y)) := by
  have he := (odd_hop s e).estimate ha β
  rw [hop_t] at he
  have hr (z : X) := rms_contract ha β (c_bound s z).transp
  have e' := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hr x (c s y)) (hr y (c s x))) (rms_nonneg ..))
  apply (mul_le_mul_of_nonneg_left e' ht.le).trans
  have hh (z : X) := young_cost hU t (rms B β (mismatch x)) (rms B β (c s z))
  simp only [rms_sq ha,mismatch_t,mismatch_sq] at hh
  unfold num
  linarith only [hh x,hh y]

theorem activity_le (ha : B.IsSymm) (β : ℝ) (ht : 0 < t) (hU : 0 < U)
    {x y : X} (e : x ≠ y) :
    activityEV B β t x y ≤ U/32*ev B β (mismatch x) +
      16*scale t U*(ev B β (siteN x) + ev B β (siteN y)) := by
  rw [activityEV,mul_add,siteN,siteN,ev_add,ev_add]
  linarith only [young_hop ha β ht hU e false,young_hop ha β ht hU e true]

variable [AddCommGroup X] [AddCommGroup Y] {δ : Bool → X} {ε : Bool → Y}
  {η : Y → Dir Bool → ℝ} {f : Y → X} {w : Arc X Bool → ℝ}
  (hs : Simple δ) (b : Fit δ ε f η)
local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "J" => scale t U
local notation "V" => (Fintype.card Y:ℝ)

def mass (δ : Bool → X) (B : Op X) (β t : ℝ) (x : X) :=
  ∑ j : Dir Bool, activityEV B β t x (near δ x j)

omit [AddCommGroup Y] in
theorem mass_nn (δ : Bool → X) (B : Op X) (β : ℝ) (ht : 0 < t) (x : X) :
    0 ≤ mass δ B β t x := sum_nonneg fun j _ => by unfold activityEV; positivity

include hs b

theorem activity_sum (ha : B.IsSymm) (β : ℝ) (ht : 0 < t) (hU : 0 < U) :
    (∑ y, mass δ B β t (f y)) ≤ U/8*ev B β (singles f) +
      128*J*ev B β (number f) + 32*J*surface η := by
  have hj : 0 < J := by unfold scale; positivity
  have e (y : Y) (j : Dir Bool) : activityEV B β t (f y) (near δ (f y) j) ≤
      U/32*ev B β (mismatch (f y)) +
      16*J*(ev B β (siteN (f y)) + ev B β (siteN (f (near ε y j)))) + 32*J*η y j := by
    apply (activity_le ha β ht hU (hs.distinct δ (f y) j).symm).trans
    have en : ev B β (siteN (near δ (f y) j)) ≤ ev B β (siteN (f (near ε y j))) + 2*η y j := by
      rcases lt_or_ge (η y j) 1 with h|h
      · rw [b.interior y j h]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (b.nn y j))
      linarith only [site_cap ha β (near δ (f y) j),site_nn ha β (f (near ε y j)),h]
    linarith only [mul_le_mul_of_nonneg_left en hj.le]
  have he := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun j _ => e y j
  have hn := number_total B β ε f
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,dir_card,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum] at he hn
  rw [singles,ev_sum,surface]
  unfold mass
  have hn' := congrArg (J * ·) hn
  linarith only [he,hn']

variable {L : ℕ} [NeZero L] (h : Region t U ν β) (hw : Flat ν w)
  (g : Grid ε L) (hl : Real.sqrt (1/ν) ≤ L)
  (ht : surface η ≤ 8*ν^2*(Fintype.card Y:ℝ))
  (hm : 1 ≤ M) (hc : cap L ≤ 24*M)
include h hw g hl ht hm hc

theorem local_kinetic :
    (∑ y, mass δ A β t (f y)) ≤ 100000000 * J * (ν*M) * V := by
  have ha := electric_symm δ t U m hw.even
  have hj := Jpos h
  have hv := h.hν
  have hn := number_nn ha β f
  have he := local_energy h hw g b hl hs ht
  have hd := local_density h hw g b hl hs ht hm hc
  have ht' := mul_le_mul_of_nonneg_left ht hj.le
  have hu : (∑ y, ∑ j, transferEV A β t (f y) (near δ (f y) j)) ≤
      ∑ y, mass δ A β t (f y) := by
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      (le_abs_self _).trans (transfer_le A β h.ht ..)
  have hd' := mul_le_mul_of_nonneg_left hd hj.le
  have hc' := mul_le_mul_of_nonneg_right h.one (mul_nonneg hj.le hn)
  have hq : J * ν^2 * V ≤ J * (ν*M)*V := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.one.trans hm) hv.le) hj.le) (by positivity)
  linarith only [he,ht',hu,hd',hc',hq,cut_bound h hw hs b,activity_sum hs b ha β h.ht h.hU,
    show 0 ≤ J*ν^2*V by positivity]

end AH.Block
