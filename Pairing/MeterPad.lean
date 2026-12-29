module

public import Pairing.MeterLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The gate measure is a positive column supported at a single label -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "B₁" => crossing t β m

def dialPad (f : Index X I → X) (t β : ℝ) (m k : ℕ) (T : Record X (side n)) :
    Matrix (Point X I (side n)) (Label m X) ℝ :=
  Matrix.of fun i x => edgeMeasure f t β k T x i

variable {f : Index X I → X} (he : side n = side m * k) (hk : 0 < k)

include he hk

omit [AddCommGroup X] in
theorem dial_site (u : Point X I (side n)) (x : Label m X)
    (hu : dialPad f t β m k T u x ≠ 0) : π₁ u = x := by
  rw [dialPad,Matrix.of_apply,edgeMeasure] at hu
  split at hu
  · rename_i h
    obtain ⟨j,v,hv,_,rfl,hh⟩ := h
    exact Prod.ext (by
      change bandOf m k (gateSlot v j) = x.1
      apply ZMod.val_injective
      rw [band_val he hk,gateSlot,stage_clock]
      refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr ?_))
        ((Nat.le_div_iff_mul_le hk).mpr (mem_filter.mp hv).2.1)
      rw [Nat.succ_mul]
      exact (mem_filter.mp hv).2.2) hh
  contradiction

theorem dial_pad (hd : Fintype.card I ≤ 3) (ht : 0 < t) (hβ : 0 < β)
    (hf : f = head δ ∨ f = tail δ) : Pad π₁ (dialPad f t β m k T) B₁ := by
  refine ⟨crossing_nn ht hβ,Controls.reflect (fun _ x => (edgeMeasure_contact ht hβ f x).nn _),
    dial_site he hk,?_⟩
  intro x
  have hh := (edgeMeasure_contact (R := T) (k := k) ht hβ f x).integrate
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  have hv : ((inUse T (band n k x.1)).card:ℝ) ≤ k := Nat.cast_le.mpr
    ((card_le_card (filter_subset _ _)).trans (band_card _))
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have hz := gate_seven hd f hf x.2
  have hm : dt (side n)*(β*t)*(7*(k:ℝ)) = B₁ := by
    unfold crossing dt
    rw [he,Nat.cast_mul]
    field_simp
  exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hz hv (Nat.cast_nonneg _) (by norm_num))
    (by unfold dt; positivity)).trans_eq hm)

end AH.Sweep.Beacon
