module

public import Pairing.SeasonRings
public import Pairing.BgDegree
public import Pairing.FareSparse
public import Pairing.ThinCapacity
public import Pairing.PricingMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time-independent prices for thinning, row collisions and the coarse comparison -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable (P : Design I K)

open Fibre Fibre.Lane

def screenPrice (ξ : ℝ) := tighten (tighten (tighten ξ)/2)
def samplePrice (ξ : ℝ) := tighten (tighten (tighten (screenPrice ξ)))
def population (H : ℝ) := 1*(2*4+1)^4*Thinning.limit (Atlas.allowance 1 P.radius) H
def ratio := ((1*(2*4+1)^4:ℕ):ℝ) * Thinning.ratio 3 P.span (Atlas.allowance 1 P.radius)
def contact (H ξ : ℝ) := Deck.Layout.tolerance 3 P.span (P.population H) (tighten (tighten ξ))
def margin (H ξ : ℝ) := Deck.Layout.budget (Veil.rate 3 (P.population H)) (tighten ξ)
def discount (H ξ : ℝ) :=
  (P.contact H ξ*(tubeMass I P.D)^2/4) / (((8:ℝ)^Fintype.card I)^2+2)
def fraction := Lane.share ((tubeMass I P.D)^2/4) ((8:ℝ)^Fintype.card I) (7^4)

theorem screen_pos (h : 0 < ξ) : 0 < screenPrice ξ := by unfold screenPrice tighten; positivity
theorem sample_pos (h : 0 < ξ) : 0 < samplePrice ξ := by unfold samplePrice screenPrice tighten; positivity

theorem sample_le (h : 0 < ξ) (h' : ξ ≤ 1) : samplePrice ξ ≤ 1 := by
  have h₁ := (smaller_fee h.le h').2
  have h₂ : tighten (tighten ξ) ≤ 1 := (smaller_fee (sq_nonneg _) h₁).2
  have h₃ : screenPrice ξ ≤ 1 :=
    (smaller_fee (div_nonneg (sq_nonneg _) zero_le_two) (by linarith only [h₂] :
      tighten (tighten ξ)/2 ≤ 1)).2
  have h₄ := (smaller_fee (screen_pos h).le h₃).2
  have h₅ := (smaller_fee (sq_nonneg _) h₄).2
  exact (smaller_fee (sq_nonneg _) h₅).2

theorem contact_pos (H : ℝ) (h : 0 < ξ) : 0 < P.contact H ξ :=
  Deck.Layout.tolerance_pos _ _ _ (by unfold tighten; positivity)

theorem discount_pos (H : ℝ) (h : 0 < ξ) : 0 < P.discount H ξ := by
  have := tube_pos I P.D
  have := P.contact_pos H h
  unfold discount
  positivity

theorem cheap (H ξ : ℝ) : Table.cheapEnough I (P.discount H ξ) P.D (P.contact H ξ) :=
  (div_mul_cancel₀ _ (by positivity : ((8:ℝ)^Fintype.card I)^2+2 ≠ 0)).le

theorem afford (H : ℝ) (h : 0 < ξ) :
    (2*Deck.Layout.cap 3 P.span (P.population H):ℕ)*P.contact H ξ ≤ 1 :=
  Frame.affordable _ _ _ (by unfold tighten; positivity)

theorem margin_ok (H : ℝ) (h : 0 < ξ) (h' : ξ ≤ 1) :
    0 < P.margin H ξ ∧ P.margin H ξ ≤ 1 := Pricing.fraction _ _ h h'

theorem fraction_pos : 0 < P.fraction := by
  have := tube_pos I P.D
  exact share_pos (by positivity) (by positivity) _

theorem fraction_cancel (z : ℝ) :
    Lane.share (Real.exp z*(tubeMass I P.D)^2/4) (Real.exp z*8^Fintype.card I) (7^4) =
      P.fraction := by
  unfold fraction Lane.share Lane.base
  have := Real.exp_pos z
  field_simp

theorem population_bound (hh : 1 ≤ H) :
    2*(Deck.Layout.cap 3 P.span (P.population H):ℝ) ≤ P.ratio * H := by
  have ha : 0 ≤ Atlas.allowance 1 P.radius := by unfold Atlas.allowance; positivity
  have hs := Thinning.limit_ratio ha hh 3 P.span
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (1*(2*4+1)^4))
  unfold ratio population Deck.Layout.cap
  unfold Deck.Layout.cap at hm
  push_cast at hm ⊢
  linarith only [hm]

end Design

end AH.Mosaic.Atlas
