module

public import Pairing.GatePrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous near-threshold events on a spatial packing -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Gate
open Cubic.RayPath
variable {R I : Type} {m : ℕ} [NeZero m] {x : ℝ} {i j : Fin m}

variable [DecidableEq R] [Fintype R]
  {U : Spot C → Finset R} {site : R → C} {b : ℝ}

def close (q : ℝ) (v : R → ℝ) (f : R → Fin m) (s : Spot C) (z : R) :=
  |tick (f z) - v z| ≤ q^rad s

variable (hd : Measure d) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1)
  (hp : 3*b*q ≤ p) (hm : 1 ≤ q^k * m)
  (hu : ∀ s, ∀ z ∈ U s, d (site z) s.2 ≤ rad s)
  (hc : ∀ s, ((U s).card:ℝ) ≤ b^rad s)
  (ht : ∀ s, ∀ z ∈ U s, s.1 < k)
include hd hb hq hq' hp hm hu hc ht

theorem together (v : R → ℝ) :
    Joint (fair (R → Fin m)) d (marked U (close q v)) p := by
  refine grouped (w := fun s _ => 3*q^rad s) (fun _ _ _ => by positivity)
    (fun s => price hb hq hp (hc s)) ?_
  intro S hs i
  have hh := product (m := m) (fun j => (i j).val) (different hd site hu hs i)
    (fun j t => |tick t - v (i j)| ≤ q^rad j.val)
    (fun j => 3*q^rad j.val) (fun j => by positivity)
    (fun j => small _ (by positivity) (finer hq hq' hm (ht j.val _ (i j).property))) univ
  simpa only [mem_univ,forall_const,close] using hh

end Gate
end AH.Veil
