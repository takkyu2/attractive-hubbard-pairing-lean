module

public import Pairing.SeasonCutoff
public import Pairing.SeasonRun
public import Pairing.AxisPrice
public import Pairing.ScoreControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose the winding accuracy before the inverse temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Fibre.Lane Label Wick.Clock

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable {P : Design I K} (V : P.Dilute H ξ ν)

namespace Dilute

variable {V} (S : V.Schedule i) {x : ℝ}

namespace Schedule

variable {X C E : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Fintype E] {δ : I → X}
    {l n D J k' L' h' j : ℕ} {d ρ : C → C → ℕ} {u v : E → C}
    {G : Spectral.Grid δ (AH.side l)} {A₀ : Atlas I C n d}

def Steady (S : V.Schedule i) (t U : ℝ) (l : ℕ) :=
  16*(P.D*V.σ) ≤ (AH.side l:ℝ) ∧
    Beacon.Control l (Trio.periods V.A S.q*3) V.guard (Trio.runLength V.A+1)
      t U (Trio.schedule V.A) (1/32)

theorem steady (ht : 0 < t) (hu : 0 < U) : ∀ᶠ l in atTop, S.Steady t U l := by
  have hh : 0 ≤ Trio.schedule V.A := by unfold Trio.schedule; positivity
  filter_upwards [Beacon.control ht hu hh (by norm_num : (0:ℝ) < 1/32)
    (Trio.periods V.A S.q*3) V.guard (Trio.runLength V.A+1),
    eventually_ge_atTop ⌈16*(P.D*V.σ)⌉₊] with l hc hl
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (hl.trans (Nat.le_add_right l 4))),hc⟩

variable {S} [NeZero V.w]

def Regular (_G : Spectral.Grid δ (AH.side l)) (i : I) (t U μ β : ℝ)
    (A m' j k' : ℕ) :=
  ∃ hz : 0 < (Beacon.samples δ t U μ β i (AH.side j)).total,
    ∀ B : Finset (AH.Coord m'), B.card ≤ Trio.runLength A + 1 →
      (Beacon.samples δ t U μ β i (AH.side j)).law hz
        (fun T => bit (Beacon.clockBad l k' B T)) ≤ 1/4

omit [Fintype C] [Fintype E] [NeZero V.w] in
theorem Steady.regular (h : S.Steady t U l)
    (hd : Fintype.card I ≤ 3) (ht : 0 < β) (hg : β*AH.scale t U/(AH.side m':ℝ) ≤ dilate t U)
    (G : Spectral.Grid δ (AH.side l)) (μ : ℝ) :
    ∀ᶠ j in atTop, ∀ k', (∃ a, AH.side j = a+a) → AH.side j = AH.side m'*k' →
      0 < k' → Regular G i t U μ β V.A m' j k' := by
  have hf := h.2.clock X I δ G i β μ m' hd ht hg
  filter_upwards [Edition.mesh_limit.eventually hf] with j hj k heq hm hk
  obtain ⟨a,ha⟩ := heq
  obtain ⟨hz,hh⟩ := hj j a k rfl ha hm hk
  exact ⟨hz,fun B hb => (hh B hb).trans (by norm_num)⟩

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
