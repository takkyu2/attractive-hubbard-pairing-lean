module

public import Pairing.OrderScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantifiers and observables of the two physical pair estimates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

def lower3 (K ν : ℝ) := coefficient3 K * (Real.sqrt ν)^3
def lower2 (K ν : ℝ) (r : ℕ) := coefficient2 K * ν * (1+(r:ℝ))^(-exponent)

structure CubicPairs (K ν t U β : ℝ) (l : ℕ) : Prop where
  density_low : ν/1600000 ≤ density (AH.cubic l) t U (chem 3 t U ν) β
  density_high : density (AH.cubic l) t U (chem 3 t U ν) β ≤ 525000*ν
  dilute : density (AH.cubic l) t U (chem 3 t U ν) β < 1/2
  pointwise : ∀ x y, lower3 K ν ≤ G (AH.cubic l) t U (chem 3 t U ν) β x y
  condensate : lower3 K ν ≤ uniform (AH.cubic l) t U (chem 3 t U ν) β

structure SquarePairs (K ν t U β : ℝ) (l : ℕ) : Prop where
  density_low : target K ν/1600000 ≤ density (square l) t U (chem 2 t U ν) β
  density_high : density (square l) t U (chem 2 t U ν) β ≤ 525000*target K ν
  dilute : density (square l) t U (chem 2 t U ν) β < 1/2
  below : ∀ x y, lower2 K ν (R (y-x)) ≤ G (square l) t U (chem 2 t U ν) β x y
  above : ∀ x y, G (square l) t U (chem 2 t U ν) β x y ≤
    1200000*target K ν*(1+(R (y-x):ℝ))^(-power t U β K ν)
  decay : 0 < power t U β K ν

/-- The hopping bound and lattice cutoff are chosen before temperature. -/
def Realized (K ν : ℝ) (F : ℝ → ℝ → ℝ → ℕ → Prop) :=
  ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
    winter K ≤ ν*(β*scale t U) → ∀ l, N ≤ l → F t U β l

theorem Small.lower3_pos (h : Small K ν) : 0 < lower3 K ν :=
  mul_pos (coefficient3_pos h.scale) (pow_pos (Real.sqrt_pos.mpr h.pos) _)

theorem Small.lower2_pos (h : Small K ν) (r : ℕ) : 0 < lower2 K ν r :=
  mul_pos (mul_pos (coefficient2_pos h.scale) h.pos) (Real.rpow_pos_of_pos (by positivity) _)

theorem exponent_small : exponent < 1 := by
  unfold exponent QXY.Ray.softness
  linarith only [QXY.Ray.rare_small]

theorem Realized.both {F G : ℝ → ℝ → ℝ → ℕ → Prop} (a : Realized K ν F) (b : Realized K ν G) :
    Realized K ν (fun t U β l => F t U β l ∧ G t U β l) := by
  obtain ⟨ε,N,hε,ha⟩ := a
  obtain ⟨δ,M,hδ,hb⟩ := b
  refine ⟨min ε δ,max N M,lt_min hε hδ,?_⟩
  intro t U β ht hu he hw l hl
  exact ⟨ha _ _ _ ht hu (lt_min_iff.mp he).1 hw l ((le_max_left ..).trans hl),
    hb _ _ _ ht hu (lt_min_iff.mp he).2 hw l ((le_max_right ..).trans hl)⟩

end AH.Ordered
