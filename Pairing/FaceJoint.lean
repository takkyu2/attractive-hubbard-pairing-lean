module

public import Pairing.FaceMoments
import Mathlib.Tactic.Positivity

/-! # Joint exception bounds on all translates of disjoint cells and all short bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}
local notation "d₃" => (Fintype.card I:ℝ)

open Spectral Swarm
variable {L w : ℕ} [NeZero w] (g : Grid δ L) {A : Finset X}
    {ρ : ℝ} (hw : 4*w ≤ L) (hA : Swarm.Separate g w A)

open Sweep.Panel

def outside (b : Bool) (ρ : ℝ) (x : Bits J) := if b then high ρ x else low ρ x

def readings (g : Grid δ L) (w : ℕ) [NeZero w] (t U μ β ρ : ℝ)
    (i : I) (N : ℕ) :=
  ∀ (A : Finset X) (_ : A.Nonempty) (hw : 4*w ≤ L) (hA : Swarm.Separate g w A)
    (r : Bool) (n m : ℕ) (b : Bin n) (E : Finset (Record X (side n))),
    N = side n → side n = m+m → 0 < b.len →
    duration b.indices (β*scale t U) ≤ readDelay (Fintype.card I:ℝ) (ρ/10^20) →
    (∀ T ∈ E, ∃ x, stamps b (readout (shown (places g hw hA) b.indices) T) x ∧ outside r ρ x) →
    ∑ T ∈ E, original δ t U μ β i T ≤
      8*Z δ t U μ β*Real.exp (-Swarm.size A w (Fintype.card I) ρ/10^20)

theorem joint (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hc : 2048*d₃^2*jumpFactor (ρ/10^20)*t ≤ U)
    (hl : Swarm.Law g w ρ β (H δ t U μ)) :
    ∀ᶠ N in atTop, readings g w t U μ β ρ i N := by
  unfold readings
  rw [Filter.eventually_all]
  intro A
  rw [Filter.eventually_all]
  intro h
  have : Nonempty (↥A) := h.to_subtype
  rw [Filter.eventually_all]
  intro hw
  rw [Filter.eventually_all]
  intro hA
  rw [Filter.eventually_all]
  intro r
  have hu : 0 < ρ/10^20 := by positivity
  cases r
  · exact transfer (places g hw hA) (low ρ) i (poor ρ) hs ht hU hμ hβ hu hc
      (dead hr') (poor_price g hw hA hr hl) low_gap
  exact transfer (places g hw hA) (high ρ) i (rich ρ) hs ht hU hμ hβ hu hc
    (dead hr') (rich_price g hw hA hr hl) high_gap

end AH.Census.Face
