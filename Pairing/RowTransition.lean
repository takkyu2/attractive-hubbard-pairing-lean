module

public import Pairing.StageEnds
public import Pairing.TransportBound
public import Pairing.DummyProbe
import Mathlib.Tactic.Positivity

/-! # Moving the endpoints of the physical inverse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock GibbsTrace Records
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

theorem entry_bound (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (j k : Point X I N) : |Λ j k| ≤ b := by
  have hu : 0 ≤ dt N := by unfold dt; positivity
  by_cases h : Λ j k = 0
  · rw [h,abs_zero]; positivity
  obtain ⟨l,_,_,_,hl⟩ := entry_exact h
  rw [hl,abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left (charge_rate ht hβ hμ _) hu

theorem distinct_bands (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hM : (M).det ≠ 0) (hv : R v = none) (hw : R w = none) (he : v ≠ w) :
    Transport M Λ ℛ (B v) (B w) d b 0 :=
  ⟨timed ..,split_spacetime ..,hM,band_short _,band_short _,fun _ => band_none hv,
    fun _ => band_none hw,by unfold dt; positivity,le_rfl,entry_bound ht hβ hμ,
    by rintro j k hj hk rfl; exact (he (band_disjoint hj hk)).elim⟩

theorem shared_band (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hM : (M).det ≠ 0) (hv : R v = none) {p : Fin N} (hp : p.val+1 = v.val) :
    Transport M Λ ℛ (J p v) (B v) d b 1 := by
  refine ⟨timed ..,split_spacetime ..,hM,union_short hp,band_short _,?_,fun _ => band_none hv,
    by unfold dt; positivity,zero_le_one,entry_bound ht hβ hμ,by intros; exact le_rfl⟩
  intro j hj
  rcases (union_iff hp).mp hj with rfl|h
  · exact fine_blank I R p
  exact band_none hv h

theorem gate_different (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1)
    (hv : R v = none) (hw : R w = none) (he : v ≠ w) (j k : Index X I) (x y : X) :
    |M⁻¹ (gateSlot v j,x) (gateSlot w k,y)| ≤
      |distinctRead δ t U μ β i R v w x y| + 2*(d:ℝ)*(b*(2*D)) := by
  have hm := abs_pos.mp (hq.trans_le hr)
  simpa only [distinctRead,ite_eq_right he,mul_zero,add_zero,zero_add] using
    (distinct_bands ht hβ hμ hm hv hw he).bound hb (band_gate v j) (band_gate w k)
      (band_tick v) (band_tick w) (read_bound ht hβ hμ hq hr v w he) x y

theorem gate_equal (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1)
    (hv : R v = none) (h₀ : 0 < v.val) (j k : Index X I) (x y : X) :
    |M⁻¹ (gateSlot v j,x) (gateSlot v k,y)| ≤
      D + 2*(d:ℝ)*(1 + b*(2*(D+2*(d:ℝ)))) := by
  let p : Fin N := ⟨v.val-1,by omega⟩
  have hp : p.val+1 = v.val := Nat.sub_add_cancel h₀
  have he : p ≠ v := by omega
  have hm := abs_pos.mp (hq.trans_le hr)
  have hu := (shared_band ht hβ hμ hm hv hp).bound hb
    ((union_iff hp).mpr (.inr (band_gate v j))) (band_gate v k)
    ((union_iff hp).mpr (.inl rfl)) (band_tick v) (read_bound ht hβ hμ hq hr p v he) x y
  rw [mul_one] at hu
  exact hu.trans (add_le_add (read_bound ht hβ hμ hq hr p v he x y) le_rfl)

end AH.Sweep
