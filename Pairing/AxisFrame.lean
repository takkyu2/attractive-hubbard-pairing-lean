module

public import Pairing.AxisLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common displacement offset for each label list, including private rows -/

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

variable {N : ℕ} {s : E → ℤ}

structure Axis (L : Plan u v p η J) (N : ℕ) (s : E → ℤ) where
  start : ∀ j, L.I j → ℤ
  finish : ∀ j, L.Y j → ℤ
  base : C → ℤ
  chart : ∀ j, Assigned.Chart u v (L.d j) N (finish j) base s

namespace Axis
variable (A : L.Axis N s)

def short (x : L.Out) (D : L.I x.1 → ℤ) :=
  ∀ i, Assigned.From N (A.start x.1 i) (A.finish x.1 (x.2.1 i)) (D i)

def count (L : Plan u v p η J) (N : ℕ) (s : E → ℤ) (x : L.Out) (D : L.I x.1 → ℤ) :=
  ((∑ i, D i : ℤ) : ℝ) / N - Assigned.toll s (L.current x)

omit [Fintype J] in
theorem same (hn : 0 < N) {o o' : L.Out} {D : L.I o.1 → ℤ} {D' : L.I o'.1 → ℤ}
    (h : L.index o = L.index o') (ho : L.valid o) (ho' : L.valid o')
    (hd : A.short o D) (hd' : A.short o' D') :
    count L N s o D = count L N s o' D' := by
  rcases o with ⟨j,r,a,b⟩
  rcases o' with ⟨j',r',a',b'⟩
  change Sigma.mk j a = (Sigma.mk j' a' : L.Key) at h
  cases h
  exact Assigned.compare_winding (A.chart j) hn (x := A.start j) (p := p)
    (a := a) (b := b) (b' := b') (r := r) (r' := r') (D := D) (D' := D')
    ⟨ho,hd⟩ ⟨ho',hd'⟩

end Axis
end Plan
end AH.Label
