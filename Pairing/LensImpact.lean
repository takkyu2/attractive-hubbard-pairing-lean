module

public import Pairing.LensEdge
public import Pairing.LensCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two causes for losing names to the reading of ordered-pair tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Lens
variable {Y₀ : Type} [Fintype C] [Fintype Y₀]
    {g : Y₀ → Y₀ → ℕ} {loc : Y₀ → C} {Z : Finset Y₀}
    {b N M K : ℕ} {r : Y₀ × Y₀} {u : Y₀}

open Sweep.Beacon
variable {m : ℕ} [NeZero m] {v : Ω → Y₀ × Y₀ → ℝ}
    {L : Ω → Finset (Y₀ × Y₀)} {x : C} {o : Ω} {f : Y₀ × Y₀ → Fin m}
local notation "Θ" => Gate.Draws m (Y₀ × Y₀) Ω

def high (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C) (Z : Finset Y₀)
    (K : ℕ) (v : Ω → Y₀ × Y₀ → ℝ) (o : Ω) :=
  univ.filter fun x => ∃ r : Y₀ × Y₀, r.1 ∈ Z ∧ 1/2 ≤ v o r ∧
    d (loc r.1) x ≤ K * (span g r+1)

def low (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (k : ℕ) (q : ℝ) (v : Ω → Y₀ × Y₀ → ℝ) (z : Θ) :=
  univ.filter fun x => ∃ i, close d g loc Z k q v z (i,x)

def impact (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (K k : ℕ) (q : ℝ) (v : Ω → Y₀ × Y₀ → ℝ) (z : Θ) :=
  high d g loc Z K v z.1 ∪ low d g loc Z k q v z

def covered (g : Y₀ → Y₀ → ℕ) (Z : Finset Y₀) (v : Ω → Y₀ × Y₀ → ℝ)
    (L : Ω → Finset (Y₀ × Y₀)) :=
  ∀ o (r : Y₀ × Y₀), r.1 ∈ Z → 1/2 ≤ v o r →
    ∃ e ∈ L o, span g r ≤ span g e ∧ g r.1 e.1 ≤ 9 * (span g e + 1)

omit [NeZero m] in
theorem paid (hd : Measure d) (hg : Geometry g)
    (hc : ∀ i j, d (loc i) (loc j) ≤ g i j)
    (he : covered g Z v L) (hx : x ∈ high d g loc Z K v o) :
    ∃ l, edge d g loc Z (K+10) L o (l,x) := by
  obtain ⟨r,hr,ha,hb⟩ := (mem_filter.mp hx).2
  obtain ⟨z,hz,hl,hi⟩ := he _ _ hr ha
  exact enclosed hd hg hc hr hb hz hl hi

omit [Fintype C] in
theorem choose_same [DecidableEq Y₀] (F : Ω → ℝ) :
    Gate.choose μ m (Y₀ × Y₀) (fun z => F z.1) = μ F :=
  μ.congr fun o => (Cubic.RayPath.fair _).const (F o)

end Lens
end AH.Veil
