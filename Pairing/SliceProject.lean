module

public import Pairing.SliceFactor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The centered current of a plane is orthogonal to the actual assignments off that plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label.Plan
open Function QXY.Ray Quotas Stack

variable {E C K J Ω : Type} [Fintype E] [Fintype C] [Fintype K] [Fintype J]
    {η Z B : ℝ} {u v : E → C} {p : Bool → K × C}
    {L : Plan (Stack.lift K u) (Stack.lift K v) p η J}
    {μ : Mean Ω} {x : Ω → L.Out}
attribute [local instance] keys

variable (L)

abbrev Other := Σ j : L.Key, L.I j.1 → Option (L.Y j.1)

def outside (k : K) (o : L.Out) : L.Other :=
  ⟨L.index o,hidePlane k (L.d o.1) o.2.1⟩

def rest (k : K) (G : L.Other → ℝ) (j : L.Key) :=
  otherMean u v p (L.d j.1) j.2 k (fun h => G ⟨j,h⟩)

def noiseAt (k : K) (f : (E → ℤ) → ℝ) (o : L.Out) :=
  noise L.book (L.index o) k f (plane k (L.current o))

theorem full_other (k : K) (f : (E → ℤ) → ℝ) (G : L.Other → ℝ) :
    L.full (fun o => L.noiseAt k f o * G (L.outside k o)) =
      L.full (fun o => L.noiseAt k f o * L.rest k G (L.index o)) := by
  unfold full
  refine sum_congr rfl fun j _ => congrArg (L.weight j * ·) ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_tickets,sum_tickets]
  exact congrArg ((∏ i, L.P j i (a i)) * ·) (ticket_joint (u := u) (v := v)
    (p := p) (d := L.d j) (a := a) k (noise L.book ⟨j,a⟩ k f) (fun g => G ⟨⟨j,a⟩,g⟩))

variable {L}

theorem Samples.outside_zero (h : L.Samples μ x Z) (hz : 0 < Z)
    (k : K) (f : (E → ℤ) → ℝ) (G : L.Other → ℝ) :
    μ (fun o => L.noiseAt k f (x o) * G (L.outside k (x o))) = 0 := by
  apply mul_left_cancel₀ hz.ne'
  have he := h (fun o => L.noiseAt k f o * L.rest k G (L.index o))
  rw [h (fun o => L.noiseAt k f o * G (L.outside k o)),full_other,← he]
  exact congrArg (Z * ·) (mean_cancel h.observed hz k f (L.rest k G))

end AH.Label.Plan
