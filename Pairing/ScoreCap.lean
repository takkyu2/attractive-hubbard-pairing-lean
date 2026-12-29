module

public import Pairing.ScoreGrowth
public import Pairing.ScanMoves
public import Pairing.GapLaw
public import Pairing.UnionScale
public import Pairing.Capacity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A price independent of inverse temperature and time resolution -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

open Wick
variable {m n l d r N A w : ℕ} {t U β H b ε : ℝ}

def cubic (l : ℕ) := (side l:ℝ)^3
def clockWidth (l : ℕ) := (cubic l)^3
def entryCap (b : ℝ) := 8*(b^160*(49*((b^101)^2 * (2*b^40)+1)))*b
def accessCap (l : ℕ) (b : ℝ) :=
  entryCap b * (4*clockWidth l) + (7*b^101 + 2*cubic l*entryCap b)
def panelCap (l r N : ℕ) (H b : ℝ) :=
  cubic l * H * degree 3 * b^100 / 2 + (cubic l*r + cubic l*N)
def scoreCap (l r N A : ℕ) (H b : ℝ) :=
  Flux.tripleCost ((leak b 300 * (2+7*b^101) * 131072 + 2*internalRate l b (panelCap l r N H b)) *
    (((A:ℝ)*cubic l)^2 * visitPrice l (accessCap l b) (entryCap b))) +
      2*errorBound l (2*b^163) (panelCap l r N H b)

theorem cubic_one (l : ℕ) : 1 ≤ cubic l := by
  exact one_le_pow₀ (show 1 ≤ (side l:ℝ) by unfold side; push_cast; linarith)

theorem clockWidth_one (l : ℕ) : 1 ≤ clockWidth l := one_le_pow₀ (cubic_one l)

theorem cubic_size {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
    (g : Grid δ (side l)) (hi : Fintype.card I ≤ 3) : (Fintype.card X:ℝ) ≤ cubic l := by
  rw [← Fintype.card_congr g.lay.toEquiv,torus_card,cubic,Nat.cast_pow]
  exact pow_le_pow_right₀ (by unfold side; push_cast; linarith) hi

theorem moderate_cubic : Moderate cubic := Moderate.edge.pow _

theorem moderate_panel (hh : 0 ≤ H) (hb : 0 ≤ b) (r N : ℕ) :
    Moderate (fun l => panelCap l r N H b) := by
  have v := moderate_cubic
  have hd := (show (0:ℝ) ≤ degree 3 from zero_le_one.trans (degree_one 3))
  exact ((((v.mul (.const hh)).mul (.const hd)).mul (.const (pow_nonneg hb 100))).half).add
    ((v.mul (.const (Nat.cast_nonneg r))).add (v.mul (.const (Nat.cast_nonneg N))))

theorem moderate_visit (hb : 0 ≤ b) :
    Moderate (fun l => visitPrice l (accessCap l b) (entryCap b)) := by
  have h : Moderate (fun _ => entryCap b) := .const (by unfold entryCap; positivity)
  have v := moderate_cubic
  have f : Moderate (fun l => accessCap l b) := by
    exact (h.mul ((Moderate.const (by norm_num : (0:ℝ) ≤ 4)).mul (v.pow 3))).add
      ((Moderate.const (by positivity : 0 ≤ 7*b^101)).add
        (((Moderate.const (by norm_num : (0:ℝ) ≤ 2)).mul v).mul h))
  exact h.add (((Moderate.const (by norm_num : (0:ℝ) ≤ 14)).mul Moderate.edge).mul
    (f.mul (h.mul (.const (by norm_num : (0:ℝ) ≤ 256)))))

end AH.Sweep.Beacon
