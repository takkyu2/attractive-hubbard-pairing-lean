module

public import Pairing.BandDistance
public import Pairing.Beyond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Row mass of all physical links associated to a single label -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

def sliceAt (m k : ℕ) (z : Label m X) (B : SqR (Point X I (side n))) :=
  Matrix.of fun u v => if labelAt m k u = z then B u v else 0

omit [AddCommGroup X] in
theorem row_volume (B : SqR (Point X I (side n))) (z : Label m X) :
    rowBill B π₀ z = Patch.volume (sliceAt m k z B) := by
  unfold rowBill Patch.volume
  apply sum_congr rfl
  intro u _
  by_cases h : π₀ u = z <;> simp [sliceAt,h]

omit [AddCommGroup X] in
theorem sliceAt_ne {B : SqR (Point X I (side n))}
    (h : sliceAt m k z B u v ≠ 0) : labelAt m k u = z ∧ B u v ≠ 0 := by
  simp [sliceAt] at h
  exact h

include he hk

theorem line_pairs (z : Label m X) :
    (edges (sliceAt m k z Λ)).card ≤ k * (2*Fintype.card I+1) := by
  let E := edges (sliceAt m k z Λ)
  have hh (x : E) : ∃ v j, v ∈ band n k z.1 ∧ tail δ j = z.2 ∧
      x.val.1 = (gateSlot v j,tail δ j) ∧ x.val.2 = (gateSlot v j,head δ j) := by
    obtain ⟨hl,ha⟩ := sliceAt_ne (u := x.val.1) (v := x.val.2) (mem_filter.mp x.property).2
    obtain ⟨j,hj,hd,hx,_⟩ := entry_exact ha
    obtain ⟨v,_,hv⟩ := (serviced I T).mp hj
    have hu : x.val.1 = (gateSlot v j,tail δ j) := Prod.ext hv.symm hd
    rw [hu] at hl
    exact ⟨v,j,by rw [← hl]; exact band_in he hk _ _,by rw [← hl]; rfl,hu,by rw [hv]; exact hx⟩
  choose d s hd hs hr hc using hh
  have hi (a b : E) (h₁ : d a = d b) (h₂ : s a = s b) : a = b :=
    Subtype.ext (Prod.ext (by rw [hr,hr,h₁,h₂]) (by rw [hc,hc,h₁,h₂]))
  rw [← Fintype.card_coe E,← card_univ]
  apply le_trans (gate_count δ (tail δ) (.inr rfl) d s hi
    univ (band n k z.1 ×ˢ {z.2}) fun x _ => mem_product.mpr ⟨hd x,mem_singleton.mpr (hs x)⟩)
  rw [card_product,card_singleton,mul_one]
  exact Nat.mul_le_mul_right _ (band_card ..)

theorem line_bill (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hd : Fintype.card I ≤ 3)
    (z : Label m X) : rowBill Λ π₀ z ≤ 7*(β*t/(side m:ℝ)) := by
  rw [row_volume]
  have ha : 0 ≤ dt (side n) * β * t := by unfold dt; positivity
  have h (u v) : |sliceAt m k z Λ u v| ≤ dt (side n)*β*t := by
    rw [sliceAt,Matrix.of_apply]
    split
    · exact line_weight ht hβ hμ _ _
    rw [abs_zero]; exact ha
  have hh := volume_bound _ ha h ((line_pairs he hk z).trans
    (Nat.mul_le_mul_left k (show 2*Fintype.card I+1 ≤ 7 by omega)))
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  refine hh.trans_eq ?_
  rw [dt,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end AH.Sweep.Beacon
