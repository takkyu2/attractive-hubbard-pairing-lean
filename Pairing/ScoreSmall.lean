module

public import Pairing.ScoreCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The winding error per layer vanishes on both lattices -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

open Wick
variable {m n l d r N A w : ℕ} {t U β H b ε : ℝ}

namespace Moderate
variable {p : ℕ → ℝ}

theorem internal (hb : 0 ≤ b) (hp : Moderate p) :
    Moderate (fun l => internalRate l b (p l)) := by
  have a := (Moderate.const (by norm_num : (0:ℝ) ≤ 14)).mul edge
  have e := Moderate.const (by positivity : 0 ≤ 2*b^163)
  have s := Moderate.const (by norm_num : (0:ℝ) ≤ 2)
  have u := Moderate.const (by norm_num : (0:ℝ) ≤ 1)
  exact (((a.mul e).mul s).add ((u.mul (((e.pow 2).mul a).mul hp)).mul s)).add ((u.mul e).mul a)

theorem errors (hb : 0 ≤ b) (hp : Moderate p) :
    Moderate (fun l => errorBound l b (p l)) := by
  have e := (const hb).mul ((const (by norm_num : (0:ℝ) ≤ 7)).mul edge)
  exact (e.add ((e.mul hp).mul (const hb))).mul hp

theorem triple (hp : Moderate p) : Moderate (fun l => Flux.tripleCost (p l)) := by
  exact hp.mul (((const zero_le_one).add ((const (by norm_num : (0:ℝ) ≤ 2)).mul hp)).pow 2)

end Moderate

theorem moderate_score (hh : 0 ≤ H) (hb : 0 < b) (r N A : ℕ) :
    Moderate (fun l => scoreCap l r N A H b) := by
  have e := moderate_panel hh hb.le r N
  have p := Moderate.const (by norm_num : (0:ℝ) ≤ 2)
  have a := Moderate.const (by unfold leak; positivity : 0 ≤ leak b 300 * (2+7*b^101) * 131072)
  have w := ((Moderate.const (Nat.cast_nonneg (α := ℝ) A)).mul moderate_cubic).pow 2
  exact ((a.add (p.mul (.internal hb.le e))).mul (w.mul (moderate_visit hb.le))).triple.add
    (p.mul (.errors (by positivity : 0 ≤ 2*b^163) e))

end AH.Sweep.Beacon
