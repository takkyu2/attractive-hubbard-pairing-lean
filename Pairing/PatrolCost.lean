module

public import Pairing.Patrol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices paid under the threshold density -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "x₀" => (m:ℝ)
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
local notation "u₇" => Real.exp (-x₀)

variable {D π s : ℝ}
local notation "𝑍₀" => limitDensity I
local notation "𝑍₁" => Real.exp (8*d₀)
local notation "𝑍₂" => (gapRadius I m σ)
local notation "𝑍₃" => (((2*𝑍₂+1)^d₁:ℕ):ℝ)
local notation "𝑍₄" => (π*σ^2 ≤ 𝑍₀*fill I m)
local notation "𝑍₇" => (watchCost I m)
local notation "𝑍₈" => ((24*σ^2+4*d₀)*Real.exp (-(60*x₀)))
local notation "𝑍₉" => (Real.sqrt (𝑍₈+𝑍₈)*𝑍₁)

variable (h : Patrol I m σ D c a)
include h

theorem Patrol.near (hp : 0 ≤ π) (hb : 𝑍₄) (hs : p*s ≤ c*σ^d₁) :
    p*𝑍₃*(s*π^2) ≤ 𝑍₇ := by
  have hh := dilute_price h.broad.unit hb
  have hl : p*s ≤ c*x₀^0*σ^d₁ := by simpa using hs
  rw [watchCost]
  split
  · exact h.broad.park h.dim h.region hp h.pair hl hh
  · exact h.broad.cubic_park (h.dim.resolve_left (by assumption)) h.region hp h.pair₃ hl hh

theorem Patrol.target (hp : 0 ≤ p) (hs : 0 ≤ s) (hb : 𝑍₄) (ha : p*s ≤ a) :
    p*𝑍₃*(s*π) ≤ 𝑍₇ := by
  have hh := dilute_price h.broad.unit hb
  have hl : p*s ≤ a*x₀^0 := by simpa using ha
  rw [watchCost]
  split
  · exact h.broad.fixed h.dim h.probes (limitDensity_pos I).le hp hs h.point hl hh
  · exact h.broad.cubic_fixed (h.dim.resolve_left (by assumption)) h.probes
      (limitDensity_pos I).le hp hs h.point₃ hl hh

theorem Patrol.drift (hp : 0 ≤ p) (hs : 0 ≤ s) (hb : 𝑍₄) (hc : p*s ≤ c*σ^d₁) :
    p*(s*(π*𝑍₉)) ≤ u₇ := by
  have hd := h.dim
  exact h.broad.exponential (by omega) h.high h.region hs hp h.motion (by simpa using hc) hb

end AH.Census.Group.Heat.Motion
