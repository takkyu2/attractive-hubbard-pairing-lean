module

public import Pairing.SeasonSamples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The lattice cutoff is independent of the inverse temperature -/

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

variable {o : X} {p : Bool → X}

def lower := max (V.count+S.B) (max ⌈2*(P.R*V.σ)⌉₊ (16*(4*V.w)))

theorem large (G : Spectral.Grid δ (AH.side l)) (h : S.lower ≤ l) : S.Large X l := by
  have hg := Fintype.card_congr G.lay.toEquiv
  rw [Spectral.torus_card] at hg
  have hi : Fintype.card I ≠ 0 := by have := P.dim; omega
  have he : AH.side l ≤ Fintype.card X := hg ▸ Nat.le_self_pow hi (AH.side l)
  unfold lower at h
  have hl : l ≤ AH.side l := Nat.le_add_right ..
  refine ⟨by omega,?_,by omega⟩
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈2*(P.R*V.σ)⌉₊ ≤ AH.side l by omega))

variable [NeZero V.w]

structure Supply (S : V.Schedule i) (G : Spectral.Grid δ (AH.side l)) (A₀ : Atlas I C n d) (t U μ β : ℝ) : Prop where
  large : S.Large X l
  bound : ∃ x, S.Costs t U x
  meshes : ∃ m', Coarse V.A (β*AH.scale t U) m' ∧ ∀ R : ℕ, S.Refining G A₀ t U μ β m' R

variable {S}

theorem Supply.obtain_samples (h : S.Supply G A₀ t U μ β) (hv : Streets d u v)
    (o : X) (hs : ∀ b, ¬Photo.adjacent δ (p (!b)) (p b)) :
    ∃ᶠ j in atTop, V.Certificate G A₀ i t U μ β u v o p
      (Veil.route (watchMetric I d) (A₀.locate G o (4*V.w) ∘ p)) j := by
  obtain ⟨x,hx⟩ := h.bound
  obtain ⟨m',_,hm⟩ := h.meshes
  refine (samples hx h.large hv hs (Veil.direct _ _) ?_ (hm 0)).mono fun _ he => he.2
  intro a b
  exact min_le_min (watch_below I d _ _) (Nat.add_le_add
    (min_le_min (watch_below I d _ _) (watch_below I d _ _))
    (min_le_min (watch_below I d _ _) (watch_below I d _ _)))

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
