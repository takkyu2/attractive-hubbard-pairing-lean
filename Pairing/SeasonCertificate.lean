module

public import Pairing.SeasonRecordable
public import Pairing.SeasonScan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A central cut carrying at least half of the physical partition mass -/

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

def Certificate (G : Spectral.Grid δ (AH.side l)) (A₀ : Atlas I C n d)
    (i : I) (t U μ β : ℝ) (u v : E → C) (o : X) (p : Bool → X) (ρ : C → C → ℕ) (j : ℕ) :=
  ∃ (s : Fin (AH.side j)) (z : ℝ) (Y Ω : Type) (_ : Fintype Y) (_ : Fintype Ω)
      (D₀ : Edition C Y Ω δ j t U μ β i),
    D₀.Secured u v p (pinSlot X I s) (A₀.locate G o (4*V.w) ∘ p)
      (Veil.route d (A₀.locate G o (4*V.w) ∘ p)) ρ P.span (P.population H) (7^4)
      (V.σ^Fintype.card I) (Real.exp z*(8:ℝ)^Fintype.card I)
      (Real.exp z*(tubeMass I P.D)^2/4) H ξ

namespace Schedule

variable {V} {S : V.Schedule i} {x : ℝ} [NeZero V.w]

abbrev Built (S : V.Schedule i) (G : Spectral.Grid δ (AH.side l)) (A₀ : Atlas I C n d)
    (t U μ β : ℝ) (m' j k' L' h' : ℕ) :=
  Run G A₀ i K P.v P.b (samplePrice ξ) (incoming ξ) H ν V.σ t U μ β (V.time S.B)
    P.radius V.m V.w V.a V.A S.B S.q S.W m' j k' L' h'

set_option maxHeartbeats 5000000 in
theorem certify [NeZero J] (hc : S.Costs t U x) (hf : V.fees S.B S.q t U β j)
    (hl : S.Large X l) (hv : Streets d u v) (hd : ∀ c c', d c c'+1 < D)
    (hs : ∀ b, ¬Photo.adjacent δ (p (!b)) (p b))
    (h₁ : ∀ c c', ρ c c' ≤ watchMetric I d c c')
    (h₂ : ∀ c c', ρ c c' ≤ Veil.route d (A₀.locate G o (4*V.w) ∘ p) c c')
    (h : S.Built G A₀ t U μ β m' j k' L' h')
    (hr : ∀ w : Bool → C, Pricing.Across G i t U μ β (Veil.route d w) m' V.labels
      (P.threshold+8+1) D J (screenPrice ξ) x j) :
    V.Certificate G A₀ i t U μ β u v o p ρ j := by
  have hw := V.season.width
  have hp := V.width_pos
  let : NeZero (cell K ν) := ⟨by omega⟩
  have hz : 0 + Trio.runLength V.A*k' ≤ AH.side j := by
    rw [h.rows,zero_add]
    exact Nat.mul_le_mul_right _ (by have := h.coarse.room; omega)
  obtain ⟨F,j₁,j₂,_,ha,hy,ht,⟨𝕍⟩⟩ := Run.scan h hz
  have hn := recording hc hf hl hv hd hy ht
  obtain ⟨Y,Ω,hY,hΩ,D₀,he⟩ := A₀.key_certified (J₅ := J) (ρ₈ := ρ) (ξ := ξ)
    o G 𝕍 ha h hn hs le_rfl rfl rfl rfl P.span_le hc.pos hc.one rfl h₁ h₂ hr
  exact ⟨𝕍.middle.row,_,Y,Ω,hY,hΩ,D₀,he⟩

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
