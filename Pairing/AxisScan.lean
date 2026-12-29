module

public import Pairing.AxisPins
public import Pairing.AxisSteady
public import Pairing.AxisVolume
public import Pairing.SeasonCertificate
public import Pairing.SeasonVoteAxis
public import Pairing.TrioBuffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Read the winding on the central window of a physical run -/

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

variable {X C E : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Fintype E] {δ : I → X}
    {l n D J k' L' h' j : ℕ} {d ρ : C → C → ℕ} {u v : E → C}
    {G : Spectral.Grid δ (AH.side l)} {A₀ : Atlas I C n d}

variable {o : X} {p : Bool → X}

def Measured (G : Spectral.Grid δ (AH.side l)) (A₀ : Atlas I C n d)
    (i : I) (t U μ β : ℝ) (u v : E → C) (jump : E → ℤ) (j : ℕ) :=
  ∃ (s : Fin (AH.side j)) (z : ℝ) (Y Ω : Type) (_ : Fintype Y) (_ : Fintype Ω)
      (D₀ : Edition C Y Ω δ j t U μ β i),
    D₀.Secured u v (taps δ i) (pinSlot X I s) (A₀.locate G 0 (4*V.w) ∘ taps δ i)
      d (watchMetric I d) P.span (P.population H) (7^4)
      (V.σ^Fintype.card I) (Real.exp z*(8:ℝ)^Fintype.card I)
      (Real.exp z*(tubeMass I P.D)^2/4) H ξ ∧
    ∃ F : D₀.stencil.album.Lifts u v (AH.side l) jump,
      F.error (D₀.turns (AH.side l)) (Torque.error l)

namespace Schedule

variable {V} {x : ℝ}

variable {base : C → ℤ} {jump : E → ℤ} {S : V.Schedule i} [NeZero V.w]
local notation "π₀" => (A₀.locate G 0 (4*V.w))
local notation "p₀" => (taps δ i)
local notation "f₀" => (fun x => ((ZMod.val (Cell.coord G 0 x i)):ℤ))
local notation "r₀" => (Assigned.Chart u v π₀ (AH.side l) f₀ base jump)

set_option maxHeartbeats 6100000 in
theorem scan_axis [NeZero J] (hc : S.Costs t U x) (hf : V.fees S.B S.q t U β j)
    (hl : S.Large X l) (hv : Streets d u v) (hd : ∀ c c', d c c'+1 < D)
    (h : S.Built G A₀ t U μ β m' j k' L' h')
    (hr : ∀ w : Bool → C, Pricing.Across G i t U μ β (Veil.route d w) m' V.labels
      (P.threshold+8+1) D J (screenPrice ξ) x j)
    (ha₀ : r₀) (hs : S.Steady t U l) (hg : Regular G i t U μ β V.A m' j k') :
    V.Measured G A₀ i t U μ β u v jump j := by
  have hw := V.season.width
  have hp := V.width_pos
  let : NeZero (cell K ν) := ⟨by omega⟩
  have hz : 0 + Trio.runLength V.A*k' ≤ AH.side j := by
    rw [h.rows,zero_add]
    exact Nat.mul_le_mul_right _ (by have := h.coarse.room; omega)
  obtain ⟨F,j₁,j₂,_,ha,hy,ht,⟨𝕍⟩⟩ := Run.scan h hz
  have hn := recording hc hf hl hv hd hy ht
  have h₀ : (π₀ ∘ p₀) true = (π₀ ∘ p₀) false := taps_cell G A₀ i (by omega)
  have h₁ := same_route A₀ h₀
  have h₂ : ∀ c c', watchMetric I d c c' ≤ Veil.route d (π₀ ∘ p₀) c c' := by
    rw [h₁]
    exact watch_below I d
  obtain ⟨_,hg'⟩ := hg
  obtain ⟨Y,Ω,hY,hΩ,D₀,he,hF⟩ := A₀.key_axis (J₅ := J) (ρ₈ := watchMetric I d)
    (ξ := ξ) (p₉ := p₀) (θ := 1/32) (A₇ := Trio.runLength V.A+1)
    0 G 𝕍 ha h hn (taps_apart G i) le_rfl rfl rfl rfl P.span_le hc.pos hc.one rfl
    (fun _ _ => le_rfl) h₂ hr ha₀ hs.1 (taps_near G i _) hs.2 ha.band_count h₀
    (hg' _ ha.band_count)
  rw [h₁] at he
  exact ⟨𝕍.middle.row,_,Y,Ω,hY,hΩ,D₀,he,hF⟩

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
