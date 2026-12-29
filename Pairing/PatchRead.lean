module

public import Pairing.PatchLocal

/-! # Transfer a local scan to the common clock, then recover each incident fixed move -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
local notation "🅜" => (windowStrip T 🅙 🅚)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}
local notation "🅰" => (fixedMoves δ T 🅙 🅚 ψ Zone)
local notation "🅱" => (fixedStock δ T 🅙 🅚 ψ Zone)

variable (f : LocalScan δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ x)
local notation "🅵" => (staticPool δ S A (LocalScan.record f) L v S₀ (LocalScan.erased f))
local notation "🅶" => (guardStock δ S A (LocalScan.record f) L t U μ β)
local notation "🅷" => (LocalFlow δ T 🅙 🅚 ψ (LocalScan.area f) 🅵)

namespace LocalScan
include f

theorem flow (hs : Simple δ) : 🅷 :=
  (static_flow hs f.cover (fun _ h => f.clear _ h _ (.inl rfl))
    (fun _ h => f.clear _ h _ (.inr (.inl rfl))) f.law).copy f.clock

theorem nearby (hy : Photo.adjacent δ x s.site) : f.area s.site :=
  f.wide _ hy _ (.inl rfl)

theorem stored (hy : Photo.adjacent δ x s.site) (hh : 🅜 s) : s ∈ 🅶 :=
  (hh.copy f.clock.swap).stored (f.cover _ (f.nearby hy))

theorem read (hs : Simple δ) (hp : P ∈ 🅰) (hl : P.leg s)
    (hy : Photo.adjacent δ x s.site) : P ∈ 🅵 :=
  (f.flow hs).read (fixedMoves.sign hp) hl (f.wide _ hy)

theorem total (hs : Simple δ) (hg : s ∈ 🅱) (hy : Photo.adjacent δ x s.site) :
    flowAt 🅰 s = ψ s := by
  apply (f.flow hs).balance (f.wide _ hy) hg
  intro P hp Q hq hl hr
  exact watched.unique_leg (staticPool.mem.mp hp).1 (staticPool.mem.mp hq).1 hl hr

end LocalScan

end AH.Census.Group.Heat.Motion.Passage
