module

public import Pairing.PatchMoves

/-! # A scan whose erased ledger agrees on a neighborhood supplies a local flow -/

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
local notation "🅕" => (staticPool δ S A T L v S₀ E)
local notation "🅖" => (guardStock δ S A T L t U μ β)
local notation "🅘" => (flowAt 🅕)

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
local notation "🅞" => (Cleared δ S A T L)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}
local notation "🅡" => (LocalFlow δ T τ₀ τ₂ ψ W V)
local notation "🅤" => (LocalFlow δ T 🅙 🅚 ψ W 🅕)

theorem LocalFlow.copy (h : 🅡) (hc : sameClock T T') :
    LocalFlow δ T' τ₀ τ₂ ψ W V where
  cross _ hp _ hq hn := shift_unlinkable hc (h.cross _ hp _ hq hn)
  law _ hx hs := h.law _ hx (hs.copy hc.swap)
  active P hp s hl hx hs := by
    obtain ⟨ho,hu,hd,he⟩ := h.active P hp s hl hx (hs.copy hc.swap)
    exact ⟨ho.copy hc,hu.copy hc,hd.copy hc,he⟩

theorem static_flow (hs : Simple δ)
    (hh : ∀ x, W x → ∀ u, 🅙 < u → u ≤ 🅚 → (u,x) ∈ covered 🅖)
    (h₁ : ∀ x, W x → 🅞 a₁ x) (h₂ : ∀ x, W x → 🅞 a₂ x)
    (hw : ∀ s ∈ 🅖, W s.site → 🅘 s = ψ s) : 🅤 := by
  refine ⟨static_cross,fun s hx h => hw _ (h.stored (hh _ hx)) hx,?_⟩
  intro P hp s hl hx h
  have hg := h.stored (hh _ hx)
  have ho := static_hop hs hp hl hg
  obtain ⟨hu,hd⟩ := static_interval hs hp hl hg h (h₁ _ hx) (h₂ _ hx)
  exact ⟨ho,hu,hd,static_signs hp ho⟩

end AH.Census.Group.Heat.Motion.Passage
