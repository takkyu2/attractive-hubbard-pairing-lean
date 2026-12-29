module

public import Pairing.ListLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate deficits before the label draw from missing certificates after it -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

def extra (L : Plan u v p η J) (H B : ℝ) (o : L.Out) :=
  L.low B (L.index o) \ L.need H (L.before o)

def goodPins (L : Plan u v p η J) (H : ℝ) (r : L.In) := ∀ z, p z ∉ L.need H r

theorem Samples.event (h : L.Samples μ x Z) (hz : 0 < Z) (A : L.Out → Prop)
    (M : ℝ) (he : ∀ j (r : L.I j ≃ L.Y j),
      (∑ a, ∑ b, mass u v p (L.d j) (L.P j) (shut (L.I j)) r a b *
        bit (A ⟨j,r,a,b⟩)) ≤ M * raw (L.K j) (shut (L.I j)) r) :
    μ (fun o => bit (A (x o))) ≤ M := by
  apply le_of_mul_le_mul_left _ hz
  rw [h (fun z => bit (A z)),mul_comm Z,← h.base,closed,full,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm M]
  refine mul_le_mul_of_nonneg_left ?_ (L.nn j)
  simp only [mul_one,mul_sum]
  exact sum_le_sum fun r _ => he j r

theorem Samples.extra (h : L.Samples μ x Z) (hz : 0 < Z) (H B : ℝ) (R : Finset C) :
    μ (fun o => bit (R ⊆ L.extra H B (x o))) ≤ Low.price η H B ^ R.card := by
  refine h.event hz (fun o => R ⊆ L.extra H B o) _ ?_
  intro j r
  have hp := L.terms j
  by_cases hg : Disjoint R (L.need H ⟨j,r⟩)
  · have hs (c) (hc : c ∈ R) : H ≤ supply (L.G j) (L.d j) (shut (L.I j)) r c :=
      le_of_not_gt fun he => disjoint_left.mp hg hc (mem_filter.mpr ⟨mem_univ _,he⟩)
    refine le_trans ?_ (hp.shortage _ _ R hs)
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
      (bit_mono fun he => Subset.trans he sdiff_subset) (mass_nn _ _ _ _ _ hp.pos ..)
  have hn (a : L.ListAt j) (b : L.I j → Bool) : ¬R ⊆ L.extra H B ⟨j,r,a,b⟩ :=
    fun he => hg (Disjoint.mono_left he sdiff_disjoint)
  simp only [fun a b => bit_false (hn a b),mul_zero,sum_const_zero]
  exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
    (prod_nonneg fun _ _ => hp.nonneg ..)

end Plan
end AH.Label
