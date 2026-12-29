module

public import Pairing.ProfileTrial
public import Pairing.JastrowRadius
public import Pairing.Dressing
public import Pairing.FreeEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A negative pressure cost forces a dilute reservoir of real pairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Jastrow Spectral Rotation

structure Region (t U ν β : ℝ) : Prop where
  ht : 0 < t
  hU : 0 < U
  hν : 0 < ν
  tiny : ν ≤ 1 / 1000000
  small : t/U ≤ ν^2 / 1000000000000000
  low : 1000000000 ≤ ν * (β * scale t U)

variable {t U ν β : ℝ}

theorem Region.window (h : Region t U ν β) : Window t U ν β := by
  refine ⟨h.ht,h.hU,h.hν,h.tiny,?_,by linarith only [h.low]⟩
  linarith only [h.small,mul_le_mul_of_nonneg_right h.tiny h.hν.le,h.hν]

theorem Region.two (h : Region t U ν β) : 2 ≤ ν * (β * scale t U) :=
  by linarith only [h.low]

theorem Region.one (h : Region t U ν β) : ν ≤ 1 := by linarith only [h.tiny]

private theorem trial_algebra {d P V M l : ℝ} (hv : 0 < ν) (hm : 1 ≤ M)
    (hV : 0 ≤ V) (hl : l ≤ ν^2 / 1000000000000000)
    (hd : activity ν M/2 * V ≤ d)
    (hp : P ≤ 1584 * activity ν M ^ 2 / M * V) :
    P - ν*d + 1000000000 * V * l ≤ -(ν * (ν*M) / 400000) * V := by
  have hm' := zero_lt_one.trans_le hm
  have he : 1584 * activity ν M ^ 2 / M = 1584 * ν^2*M / 100000^2 := by
    unfold activity; field_simp
  rw [he] at hp
  unfold activity at hd
  linarith only [hp,mul_le_mul_of_nonneg_left hd hv.le,
    mul_le_mul_of_nonneg_left hl hV,
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ν^2*V),
    show 0 ≤ ν^2*V by positivity]

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {M : ℝ} {f : X → X → ℝ}
  (hs : Simple δ) (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
  (h : Region t U ν β) (hm : 1 ≤ M) (hf : Shape δ f (activity ν M) M)

local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "A" => H δ t U m
local notation "V" => (Fintype.card X:ℝ)

include hs hd h hm hf

theorem pressure_trial :
    pot A β ≤ -scale t U * (ν * (ν*M) / 400000) * V := by
  let p := activity ν M
  have hc := h.window.cold hd
  have hν := h.hν
  have hm' := zero_lt_one.trans_le hm
  have hp : 0 < p := by unfold p activity; positivity
  let u := vector f (Real.sqrt p)
  have hu : 0 < mass u := positive f _
  have he := dressed_trial δ hs (by omega) (paired f (Real.sqrt p)) h.ht h.hU hν.le
    hc.hν' hc.hβ hu
  have ha := trial_algebra hν hm (mul_nonneg (Nat.cast_nonneg _) hu.le) h.small
    (trial_count hf hp) (trial_cost hf hp hm hs (by omega))
  apply le_of_mul_le_mul_right _ hu
  exact he.trans ((mul_le_mul_of_nonneg_left ha hc.Jpos.le).trans_eq (by ring))

theorem density_lower {L : ℕ} [NeZero L] (g : Grid δ L) (hw : Real.sqrt (1/ν) ≤ L) :
    (ν*M)/1600000 ≤ density δ t U m β := by
  have hc := h.window.cold hd
  have hv := h.hν
  have hb := hc.hβ
  have hj := hc.Jpos
  have ht := mul_pos hb hj
  have e := free_energy g hs hd h.window hw h.two
  have hV : 0 < V := by positivity
  have he : β * pot A β / V ≤ -(β*scale t U) * (ν * (ν*M) / 400000) := by
    rw [div_le_iff₀ hV]
    linarith only [mul_le_mul_of_nonneg_left (pressure_trial hs hd h hm hf) hb.le]
  have hp := mul_le_mul_of_nonneg_left (perSite_nonneg δ t U m β) ht.le
  have hM := zero_lt_one.trans_le hm
  apply le_of_mul_le_mul_left _ (mul_pos hv ht)
  linarith only [he,e,hp,mul_le_mul_of_nonneg_right h.low (mul_pos hv hM).le,
    mul_le_mul_of_nonneg_left hm hv.le,hv]

end AH
