module

public import Pairing.WipeSignal
public import Pairing.PinRestore

/-! # Removing complete bins does not produce new differences between pins within a bin -/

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

variable {D₀ : Set (Itinerary X)} {B₁ : Type} {B₂ : B₁ → Bin n}
local notation "𝔯" => (rawAt A A' D₀)
local notation "𝔰" => (wipe A A' D₀ T)
local notation "𝔵" => (StepMask B₂ 𝔯)

def Calmer (I : Type) [Fintype I] (T T' : Record X (side n)) (A : B → Bin n) :=
  ∀ b x, SameAt T (A b) (traceBits I T) x → SameAt T (A b) (traceBits I T') x

local notation "𝔳" => (Calmer I T T' A)

local notation "𝔴" => (Calmer I T T' A')

local notation "𝔶" => (Calmer I T 𝔰 B₂)

omit [Fintype B] [Fintype C] in
theorem StepMask.calmer (h : 𝔵) : 𝔶 := by
  intro b x he i q hi hp j p hj hq
  have hf := he i q hi hp j p hj hq
  rw [wipe_slot hp,wipe_slot hq,hf]
  have hh : 𝔯 ((B₂ b).stage i) x ↔ 𝔯 ((B₂ b).stage j) x :=
    ⟨h b x i j hi hj,h b x j i hj hi⟩
  simp only [hh]

theorem wipe_calm (h₁ : Ribbon S A L) (h₂ : Ribbon S' A' L)
    (hd : Disjoint S S') (he : 𝔰 = T') : 𝔳 ∧ 𝔴 := by
  subst T'
  have h := rawAt.uniform (D₀ := D₀) h₁ h₂ hd
  exact ⟨h.1.calmer,h.2.calmer⟩

end AH.Census.Group.Heat.Motion.Passage
