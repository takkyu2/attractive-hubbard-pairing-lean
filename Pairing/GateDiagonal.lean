module

public import Pairing.AdjustedRead
public import Pairing.TickProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Equal-stage gates, including the first stage of the sweep -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick Wick.Clock GibbsTrace Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N : ℕ} {R : Record X N}
  {v w : Fin N} {s : Stamp N (width X I)}

local notation "m" => width X I
local notation "τ" => tick m

local notation "B" => runBand X I
local notation "J" => unionBand (X := X) (I := I)
local notation "M" => spacetime δ t U μ β i R
local notation "Λ" => lines δ t U μ β R
local notation "ℛ" => finePins I R
local notation "d" => (m+1 : ℕ)
local notation "b" => (dt N * (β*t))

variable {q : ℝ}
local notation "D" => (envelope X I β t / q)

theorem diagonal_tick (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (v : Fin N) (x y : X) :
    |M⁻¹ (τ v,x) (τ v,y)| ≤ D := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_le v.val).trans_lt v.isLt))
  have hh := word_bound (P := fun j => board δ t U μ β i R j * if j = v then transfer x y else 1)
    (r := width X I*(dt N*(β*t))) (fun j => by
      have he : Bound (if j = v then transfer x y else 1) 1 := by
        split
        · exact transfer_bound ..
        exact unit_bound _
      simpa only [mul_one] using (letter_envelope ht hβ hμ δ i R j).mul he (by positivity) zero_le_one)
  rw [dt,mul_left_comm (N:ℝ),mul_inv_cancel_left₀ hn] at hh
  have hc : |(M).adjugate (τ v,x) (τ v,y)| ≤ envelope X I β t := by
    rw [staged_signal]
    exact abs_le.mpr ⟨neg_le.mp (by rw [← trace_neg]; exact Wire.trace_bound hh.neg),
      Wire.trace_bound hh⟩
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,div_eq_inv_mul]
  exact mul_le_mul (one_div_le_one_div_of_le hq hr |> fun h => by simpa only [one_div] using h)
    hc (abs_nonneg _) (by positivity)

theorem equal_stage (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1)
    (hv : R v = none) (j k : Index X I) (x y : X) :
    |M⁻¹ (gateSlot v j,x) (gateSlot v k,y)| ≤ coincide X I β t q := by
  have hm := abs_pos.mp (hq.trans_le hr)
  have he : Transport M Λ ℛ (B v) (B v) d b 1 :=
    ⟨timed ..,split_spacetime ..,hm,band_short _,band_short _,fun _ => band_none hv,
      fun _ => band_none hv,by unfold dt; positivity,zero_le_one,entry_bound ht hβ hμ,
      by intros; exact le_rfl⟩
  have hu := he.bound hb (band_gate v j) (band_gate v k) (band_tick v) (band_tick v)
    (diagonal_tick ht hβ hμ hq hr v) x y
  rw [mul_one] at hu
  have hD : 0 ≤ D + 2*(d:ℝ) := by unfold envelope; positivity
  change _ ≤ 2*(D+2*(d:ℝ))
  linarith only [hu,diagonal_tick ht hβ hμ hq hr v x y,mul_le_mul_of_nonneg_right hb hD]

theorem all_stages (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1)
    (hv : R v = none) (hw : R w = none) (j k : Index X I) (x y : X) :
    |M⁻¹ (gateSlot v j,x) (gateSlot w k,y)| ≤
      |distinctRead δ t U μ β i R v w x y| + dt N * readingDrift X I β t q +
        if v = w then coincide X I β t q else 0 := by
  by_cases he : v = w
  · subst w
    rw [ite_eq_left rfl]
    exact le_add_of_nonneg_of_le (by unfold readingDrift envelope dt; positivity)
      (equal_stage ht hβ hμ hq hr hb hv j k x y)
  rw [ite_eq_right he,add_zero]
  refine (gate_different ht hβ hμ hq hr hb hv hw he j k x y).trans_eq ?_
  unfold readingDrift; dsimp only; ring

end AH.Sweep
