module

public import Pairing.AxisScan
public import Pairing.SeasonSupplyGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retain a usable band on cofinally many time partitions -/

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

variable {base : C → ℤ} {jump : E → ℤ} {S : V.Schedule i} [NeZero V.w]
local notation "π₀" => (A₀.locate G 0 (4*V.w))
local notation "f₀" => (fun x => ((ZMod.val (Cell.coord G 0 x i)):ℤ))
local notation "r₀" => (Assigned.Chart u v π₀ (AH.side l) f₀ base jump)

set_option maxHeartbeats 2700000 in
theorem refine_axis (hc : S.Costs t U x) (hl : S.Large X l) (hv : Streets d u v)
    (h : S.Refining G A₀ t U μ β m' N)
    (ha₀ : r₀) (hs : S.Steady t U l) :
    ∃ᶠ j in atTop, V.Measured G A₀ i t U μ β u v jump j := by
  obtain ⟨j,k,L,r,_,h₀⟩ := Filter.Frequently.exists h
  let D := (univ : Finset (C × C)).sup (fun e => d e.1 e.2)+2
  have hd : ∀ c c', d c c'+1 < D := by
    intro c c'
    have he := Finset.le_sup (s := univ) (f := fun e : C × C => d e.1 e.2) (mem_univ (c,c'))
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le he)
  have hx := pow_pos hc.screen.pos D
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/x^D)
  have he : 1 ≤ x^D*(J:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hx).mp hJ.le
  let : NeZero J := ⟨(Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 1/x^D).trans hJ)).ne'⟩
  have ha := Run.across (ξ := ξ) (D₉ := D) (J₅ := J) A₀ G h₀ hc.screen he
  have hb := hc.refine h₀.conditions.pair h₀.conditions.temp
  have ht := h₀.conditions
  have hg := hs.regular ht.dim ht.temp (ht.fast.trans ((by norm_num : (4:ℝ)/3 ≤ 1024).trans
    ht.lower.base)) G μ
  refine (Filter.Frequently.and_eventually h (ha.and (hb.and hg))).mono ?_
  rintro j ⟨⟨k,L,r,_,hr⟩,hs₁,hs₂,hs₃⟩
  exact scan_axis hc hs₂ hl hv hd hr hs₁ ha₀ hs (hs₃ _ hr.even hr.rows hr.pos)

theorem Supply.measured (h : S.Supply G A₀ t U μ β) (hv : Streets d u v)
    (ha₀ : r₀) (hs : S.Steady t U l) :
    ∃ᶠ j in atTop, V.Measured G A₀ i t U μ β u v jump j := by
  obtain ⟨x,hx⟩ := h.bound
  obtain ⟨m',_,hm⟩ := h.meshes
  exact refine_axis hx h.large hv (hm 0) ha₀ hs

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
