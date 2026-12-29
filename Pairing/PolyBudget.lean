module

public import Pairing.PolyBox
public import Pairing.PolyAdd
public import Pairing.PolyDown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of the change in the inverse upon adding one polymer -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

structure Small (w : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  unit : ∀ i, w i ≤ 1
  rare : ∀ (U : Finset I) i, i ∉ U →
    P.amount i * 2^(P.used i).card * Real.exp (∑ j ∈ U \ P.near U i, w j) ≤ w i/2
  total : ∀ (U : Finset I) (x : X), ∑ j ∈ U.filter (fun i => x ∈ P.ready i), w j ≤ 1/4

def bound (w : I → ℝ) (U : Finset I) :=
  ∀ (V : Finset I), V ⊆ U → ∀ (f g : Finset X → ℝ), P.apply U f = P.apply V g →
    ∀ (T : Finset X) (M : ℝ), box T g M →
    box T (f-g) ((Real.exp (∑ j ∈ U \ V, w j) - 1)*M)

theorem bound_full (h : P.bound w U) (hv : V ⊆ U)
    (he : P.apply U f = P.apply V g) (hm : box T g M) :
    box T f (Real.exp (∑ j ∈ U \ V, w j) * M) := by
  apply (hm.recover (h V hv _ _ he T M hm)).mono
  exact le_of_eq (by ring)

theorem single_raw (hs : P.Small w) (h : P.bound w U) (hi : i ∉ U)
    (he : P.apply (insert i U) f = P.apply U g) (hm : box T f M) :
    box T (f-g) (w i/2 * M) := by
  have hd : P.apply U (g-f) = P.apply (P.near U i) (P.step i f) := by
    rw [map_sub,← he,P.more hi,add_sub_cancel_left]
  have hh := P.bound_full h (show P.near U i ⊆ U from filter_subset ..) hd (P.cut i hm)
  have ht := mul_le_mul_of_nonneg_right (hs.rare U i hi) hm.pos
  intro R hR
  specialize hh R hR
  rw [Pi.sub_apply,abs_sub_comm] at hh
  rw [Pi.sub_apply]
  exact hh.trans ((le_of_eq (by ring)).trans ht)

theorem single (hs : P.Small w) (h : P.bound w U) (hi : i ∉ U)
    (he : P.apply (insert i U) f = P.apply U g) (hm : box T g M) :
    box T (f-g) (w i * M) := by
  obtain ⟨R,hR,hr⟩ := box.peak T f
  have hw := hs.unit i
  have hb := P.single_raw hs h hi he hr
  have hh := hm.recover hb R hR
  have hu : |f R| * 2^R.card ≤ 2*M := by
    have hn : 0 ≤ |f R| * 2^R.card := by positivity
    linarith only [hh,mul_le_mul_of_nonneg_right hw hn]
  apply hb.mono
  exact (mul_le_mul_of_nonneg_left hu (div_nonneg (hs.nn i) (by norm_num))).trans_eq (by ring)

end System
end AH.Cluster
