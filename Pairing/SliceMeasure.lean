module

public import Pairing.SliceSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum one-plane oscillation errors over an arbitrary number of layers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Stack Plate Risk QXY QXY.Dipole
variable {n : ℕ} {K : Type} [Fintype K] {k : K} {D : ℝ} {T : Rates η D}
  {p' : Bool → K × Site n}
  {L : Plan (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p' η J}
  {x : Ω → L.Out}

attribute [local instance] keys

namespace Plan.Samples

theorem localized [Fintype Ω] {N : ℕ}
    (h : L.Samples μ x Z) (hz : 0 < Z)
    (hc : L.room (D*T.H)) (hs : L.Layers μ x T.H)
    (d : Bool) (A : L.Axis N (fun e => Assigned.seam d e.2))
    (hn : 0 < N) (R : ∀ o, L.I (x o).1 → ℤ)
    (hr : ∀ o, prob μ o ≠ 0 → A.short (x o) (R o))
    (W : Ω → ℝ)
    (he : ∀ k o w, prob μ o ≠ 0 → prob μ w ≠ 0 → L.outside k (x o) = L.outside k (x w) →
      |W o - W w - (((∑ i, R o i : ℤ):ℝ)/N - ((∑ i, R w i : ℤ):ℝ)/N)| ≤ B) :
    (Fintype.card K:ℝ) * (reward 8 / 64 - 2*B^2) ≤ μ (fun o => (W o)^2) := by
  let f := fun t => Park.crossings n t d
  have hl (k) : reward 8 / 32 ≤ μ (fun o => (L.noiseAt k f (x o))^2) := by
    have hh := ((h.stack hz hc hs).each k).wind d (fun j => -average L.book j k f)
    simpa only [noiseAt,noise,sub_eq_neg_add,f] using hh
  rw [show reward 8 / 64 = reward 8 / 32 / 2 by ring]
  refine h.oscillation hz f W hl (fun k o w ho hw heq => ?_)
  have hk : L.index (x o) = L.index (x w) := congrArg Sigma.fst heq
  have hh := A.same hn hk (h.valid hz ho) (h.valid hz hw) (hr o ho) (hr w hw)
  unfold Axis.count at hh
  rw [Assigned.crossing_all,Assigned.crossing_all] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) (he k o w ho hw heq)
  unfold Stack.transverse at hh
  unfold f
  linarith only [hh]

end Plan.Samples
end AH.Label
