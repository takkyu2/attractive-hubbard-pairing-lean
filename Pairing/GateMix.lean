module

public import Pairing.GateJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform threshold bounds still hold when the centre values depend on the physical record -/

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

abbrev Draws (m : ℕ) (R Ω : Type) := Ω × (R → Fin m)

def choose (μ : Mean Ω) (m : ℕ) [NeZero m] (R : Type) [Fintype R] [DecidableEq R] :
    Mean (Draws m R Ω) := μ.bind fun o => (fair (R → Fin m)).map (Prod.mk o)

def failure (U : Spot C → Finset R) (q : ℝ) (v : Ω → R → ℝ) (z : Draws m R Ω) (s : Spot C) :=
  marked U (close q (v z.1)) z.2 s

variable (hd : Measure d) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1)
  (hp : 3*b*q ≤ p) (hm : 1 ≤ q^k * m)
  (hu : ∀ s, ∀ z ∈ U s, d (site z) s.2 ≤ rad s)
  (hc : ∀ s, ((U s).card:ℝ) ≤ b^rad s)
  (ht : ∀ s, ∀ z ∈ U s, s.1 < k)
include hd hb hq hq' hp hm hu hc ht

theorem mixed (v : Ω → R → ℝ) :
    Joint (choose μ m R) d (failure U q v) p :=
  fun S hS => (μ.mono (fun o => together hd hb hq hq' hp hm hu hc ht (v o) S hS)).trans_eq
    (μ.const _)

theorem rare (v : Ω → R → ℝ) {Y : Draws m R Ω → Finset C}
    (hy : ∀ z x, x ∈ Y z → ∃ i, failure U q v z (i,x)) :
    Rare (choose μ m R) d Y p := by
  refine ⟨_,k,⟨?_,hy⟩,mixed hd hb hq hq' hp hm hu hc ht v⟩
  rintro z s ⟨r,hr,_⟩
  exact ht s r hr

end Gate
end AH.Veil
