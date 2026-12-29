module

public import Pairing.LensImpact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single rare set for large kernels and for tests read outside their nominal range -/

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

variable [DecidableEq Y₀] {y : ℝ}

variable (hd : Measure d) (hD : Growth d b)
    (hG : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256)
    (hZ : ∀ x, (Z.filter fun i => loc i = x).card ≤ N)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 3*(charge b N:ℝ)*q ≤ tighten p)
include hd hD hG hZ hq hq' hp

theorem exceptional (hg : Geometry g) (hc : ∀ i j, d (loc i) (loc j) ≤ g i j)
    (hv : 1 ≤ y) (h : 8/y ≤ q^(K+10)) (hp' : 0 ≤ p) (hm : 1 ≤ q^k * m)
    (hh : Cubic.Grants μ L 8 (fun r => Sweep.Beacon.toll y (span g r)))
    (he : covered g Z v L) :
    Rare (Gate.choose μ m (Y₀ × Y₀)) d (impact d g loc Z K k q v) p := by
  refine Rare.union ?_ ?_ hp'
  · have ha := early_rare hd hD hG hZ hq hq' hp hv h hh
      (X := high d g loc Z K v) (fun _ _ => paid hd hg hc he)
    obtain ⟨A,l,ha,hj⟩ := ha
    refine ⟨fun z => A z.1,l,⟨fun z => ha.bound z.1,fun z => ha.covers z.1⟩,?_⟩
    intro S hs
    exact (choose_same (μ := μ) (m := m) (Y₀ := Y₀) (seen A S)).le.trans (hj S hs)
  exact late_rare hd hD hG hZ hq hq' hp hm v (fun _ _ hx => (mem_filter.mp hx).2)

end Lens
end AH.Veil
