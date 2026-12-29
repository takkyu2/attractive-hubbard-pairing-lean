module

public import Pairing.SeasonDosing
public import Pairing.TrioChosen
public import Pairing.TrafRate
public import Pairing.PricingAcross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar costs and exposure budgets at a fixed dilute density -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable {P : Design I K} (V : P.Dilute H ξ ν)
local notation "d₀" => Fintype.card I

def threshold (P : Design I K) := 2*((P.belt+(2*(2*P.s)+1))+1)

theorem span_le (P : Design I K) : P.span ≤ P.threshold := by
  unfold span threshold
  omega

namespace Dilute

def window := P.radius + pad V.m + 1 + 1
def count := Atlas.budget d₀ V.w V.window
def rim := rimMax d₀ V.count (Trio.runLength V.A+1)
def depth := widthBound d₀ V.w (P.radius + pad V.m + 1) + (Trio.runLength V.A+1)
def toll := targetPrice (tighten (tighten (tighten (tighten (incoming ξ))))) V.window
def guard := 2*Rules.moves I V.m V.σ
def stock := 3*V.count
def nearby := 3*Atlas.budget d₀ V.w (V.window+2*P.s)
def extra := V.nearby*V.guard + V.nearby*V.guard
def horizon := (2:ℝ)^V.extra*Trio.schedule V.A
def entries (q : ℕ) := V.stock*(Trio.periods V.A q*3)+V.stock*V.guard+V.stock
def labels := (Trio.runLength V.A + 1)*(1*(2*0+1)^4*(2*(4*V.w))^d₀)
def time (B : ℕ) := Trio.precision V.A B
def delay (I : Type) [Fintype I] (K ν : ℝ) :=
  Census.Face.readDelay (Fintype.card I:ℝ) (baseDensity I K ν/10^20)
def credit (P : Design I K) (H ξ : ℝ) :=
  Pricing.threshold (P.margin H ξ) P.threshold P.span
def bill (B : ℕ) := Pricing.bins d₀ V.count V.guard (B+V.extra) V.horizon (V.time B)
def calibrated (B q W : ℕ) (y : ℝ) :=
  Pricing.Calibrated d₀ (V.entries q) V.stock V.count V.guard (B+V.extra) P.threshold
    P.span (Trio.schedule V.A) V.horizon (V.time B) (Trio.bottom q W) (P.margin H ξ) y
def screening (x y : ℝ) := Pricing.Screening 3 V.labels (P.threshold+8+1) 1 (screenPrice ξ) x y
def fees (B q : ℕ) (t U β : ℝ) (n : ℕ) :=
  Pricing.fee d₀ (V.entries q) V.stock V.count V.guard (B+V.extra) (Trio.schedule V.A)
    V.horizon (V.time B) (dilate t U) (dt (AH.side n)*(β*U/2)) ≤ credit P H ξ
def offered (i : I) (B q W : ℕ) (ε : ℝ) :=
  Trio.Offer i V.A B q W V.count V.rim 300 V.depth V.toll (V.time B) 256 ε
def fine (B : ℕ) :=
  Motion.Fits I V.m V.count 1 V.σ P.D P.R (P.discount H ξ) (V.time B)

theorem width_pos : 0 < V.w := by
  exact_mod_cast zero_lt_one.trans_le (V.season.large.trans V.season.small)

theorem count_pos : 0 < V.count := Nat.succ_pos _

theorem toll_ok : 0 < V.toll ∧ V.toll ≤ 1 := by
  obtain ⟨ha,hb,_⟩ := target_spec V.season.regime.price V.window
  exact ⟨ha,hb⟩

theorem credit_pos (hx : 0 < ξ) (hy : ξ ≤ 1) : 0 < credit P H ξ :=
  Pricing.threshold_pos (P.margin_ok H hx hy).1 _ _

theorem delay_pos (I : Type) [Fintype I] (K ν : ℝ) : 0 < delay I K ν :=
  Census.Face.delay_pos (by positivity) _

end Dilute

end Design

end AH.Mosaic.Atlas
