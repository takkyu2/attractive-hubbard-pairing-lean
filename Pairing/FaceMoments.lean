module

public import Pairing.FaceCells
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Two one-colour thresholds leave room to pay for possible jumps -/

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

open Spectral Swarm
variable {L w : ℕ} [NeZero w] (g : Grid δ L) {A : Finset X}
    {ρ : ℝ} (hw : 4*w ≤ L) (hA : Swarm.Separate g w A)
local notation "S₀" => Swarm.size A w (Fintype.card I) ρ
local notation "g₀" => places g hw hA
local notation "p₀" => Real.exp (-S₀/10^20)

variable (hρ : 0 < ρ) (hl : Swarm.Law g w ρ β (H δ t U μ))
include hρ hl

theorem poor_price : Swarm.prob (H δ t U μ) β (duplex (pull g₀ (poor ρ))) ≤ p₀ := by
  have hx : 0 ≤ S₀ := by unfold Swarm.size; positivity
  apply le_trans (Swarm.tail β (H_symm ..) (s := -(2*S₀/10^19)) ?_ (hl.minus A hA)) _
  swap
  · rw [Real.exp_le_exp]
    linarith only [hx]
  intro i hi
  rw [Swarm.neg_potential,charge g hw hA,size_eq,neg_le_neg_iff]
  unfold duplex pull poor at hi
  linarith only [hi.1,hi.2]

theorem rich_price : Swarm.prob (H δ t U μ) β (duplex (pull g₀ (rich ρ))) ≤ p₀ := by
  have hx : 0 ≤ S₀ := by unfold Swarm.size; positivity
  apply le_trans (Swarm.tail β (H_symm ..) (s := 2*10^11*S₀) ?_ (hl.plus A hA)) _
  swap
  · rw [Real.exp_le_exp]
    linarith only [hx]
  intro i hi
  rw [charge g hw hA,size_eq]
  unfold duplex pull rich at hi
  linarith only [hi.1,hi.2]

end AH.Census.Face
