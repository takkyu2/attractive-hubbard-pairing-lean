module

public import Pairing.RideAssembly
public import Pairing.GuardLaw
import Mathlib.Tactic.Linarith

/-! # The erased field and fixed moves satisfy the required initial law on every watched leg -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}
local notation "𝝪" => (univ.image ρ)
local notation "𝝫" => (mute δ S D T L v v₁ v₂ 𝝪)
local notation "𝝭" => (Inked δ S D T L v v₁ v₂)

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)
local notation "𝝯" => (Tally δ S D T L v S₀)
local notation "𝝰" => (staticPool δ S D T L v S₀ 𝝪)
local notation "𝝲" => (Pulse.stock ℬ₁)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}
local notation "𝝷" => (Fibre.line r (fun _ => none))
local notation "𝝸" => (rider D₀ 𝝷 parts)
local notation "𝝺" => (InitialLaw 𝝲 𝝰 C₀ 𝝫)

theorem movePool.common (hp : P ∈ 𝝮) : Common I T P ∧ nextTo δ P.upper.site P.lower.site := by
  obtain ⟨hw,s',d',rfl⟩ := movePool.mem.mp hp
  obtain ⟨W',_,_,g,⟨b',hs,hd⟩,_⟩ := hw
  obtain ⟨z',u',h'⟩ := fired_of_tags hs hd
  exact ⟨(h'.pulse g (g.layout.sub _)).common (g.layout.sub _),
    (hs.near_home hd (g.read.moves _)).1⟩

theorem Tally.balance (ht : ∀ j, 𝝯 (ρ j) (parts j)) (hi : ∀ j, 𝝭 (ρ j) (𝝸 j))
    (hc : Sockets I T C₀ D₀) : 𝝺 := by
  intro s' hs
  have hh := movePool.gradient (Inked.overlay hi).1 hs
  have hp (j) (_ : j ∈ (univ : Finset κ)) :
      Pulse.gradient (𝝸 j) s' = pathNet C₀ 𝝷 s' j (parts j) := by
    apply hc.effect (movePool.assembly.colors hs)
    intro P' hP
    apply (movePool.common (δ := δ) (D := D) (L := L) (S := S) (T := T) (P := P') ?_).1
    rw [← Tally.recover ht,Pulse.joinMoves]
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hP⟩)
  rw [net,sum_congr rfl hp,← Tally.recover ht,(Tally.separate ht).total] at hh
  simp [pathNet,Pulse.central,pending,Fibre.line,sum_add_distrib,sum_sub_distrib] at hh
  rw [Equiv.sum_comp r (fun y => Pulse.unit s' (C₀.late y))] at hh
  linarith

end AH.Census.Group
