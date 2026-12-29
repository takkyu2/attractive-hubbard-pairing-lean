module

public import Pairing.PatchClosure
public import Pairing.BlankFixed

/-! # A canonical set of moves read from the required strip balances -/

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

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}
local notation "🅔" => (openHop δ T P)

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅛" => (windowStrip T τ₀ τ₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

def signedMoves (δ : I → X) (T : Record X (side n)) (τ₀ τ₂ : Stamp (side n) (Sweep.width X I))
    (ψ : Strip X I (side n) → ℝ) : Finset (Block X I n) :=
  univ.filter fun P => openHop δ T P ∧ windowStrip T τ₀ τ₂ P.upper ∧
    windowStrip T τ₀ τ₂ P.lower ∧ 0 < ψ P.upper ∧ ψ P.lower < 0

structure LocalFlow (δ : I → X) (T : Record X (side n)) (τ₀ τ₂ : Stamp (side n) (Sweep.width X I))
    (ψ : Strip X I (side n) → ℝ) (W : X → Prop) (V : Finset (Block X I n)) : Prop where
  cross : CrossFree δ T V
  law : ∀ s, W s.site → windowStrip T τ₀ τ₂ s → flowAt V s = ψ s
  active : ∀ P ∈ V, ∀ s, P.leg s → W s.site → windowStrip T τ₀ τ₂ s →
    openHop δ T P ∧ windowStrip T τ₀ τ₂ P.upper ∧ windowStrip T τ₀ τ₂ P.lower ∧
      0 < flowAt V P.upper ∧ flowAt V P.lower < 0

local notation "🅠" => (signedMoves δ T τ₀ τ₂ ψ)

local notation "🅡" => (LocalFlow δ T τ₀ τ₂ ψ W V)

theorem open_legs (ho : 🅔) (hl : P.leg s) :
    Photo.adjacent δ s.site P.upper.site ∧ Photo.adjacent δ s.site P.lower.site := by
  obtain ⟨a,b,rfl,_,hh⟩ := ho
  have ha : Photo.adjacent δ a.site b.site := of_not_not fun hn => hh (.inr hn)
  rcases hl with rfl|rfl
  · exact ⟨.inl rfl,ha⟩
  exact ⟨flip_adjacent ha,.inl rfl⟩

theorem signedMoves.window (hp : P ∈ 🅠) (hl : P.leg s) : 🅛 s := by
  obtain ⟨ho,hu,hd,_⟩ := (mem_filter.mp hp).2
  obtain ⟨a,b,rfl,_⟩ := ho
  rcases hl with rfl|rfl
  · exact hu
  exact hd

theorem LocalFlow.read (h : 🅡) (hp : P ∈ 🅠) (hl : P.leg s) (hw : (fun x => ∀ y, Photo.adjacent δ x y → W y) s.site) : P ∈ V := by
  obtain ⟨ho,hu,hd,h₁,h₂⟩ := (mem_filter.mp hp).2
  obtain ⟨ha,hb⟩ := open_legs ho hl
  apply CrossFree.recognize h.cross ho
  · rw [h.law _ (hw _ ha) hu]; exact h₁
  rw [h.law _ (hw _ hb) hd]; exact h₂

theorem LocalFlow.write (h : 🅡) (hp : P ∈ V) (hl : P.leg s)
    (hs : 🅛 s) (hw : (fun x => ∀ y, Photo.adjacent δ x y → W y) s.site) : P ∈ 🅠 := by
  obtain ⟨ho,hu,hd,h₁,h₂⟩ := h.active P hp s hl (hw _ (.inl rfl)) hs
  obtain ⟨ha,hb⟩ := open_legs ho hl
  rw [h.law _ (hw _ ha) hu] at h₁
  rw [h.law _ (hw _ hb) hd] at h₂
  exact mem_filter.mpr ⟨mem_univ _,ho,hu,hd,h₁,h₂⟩

end AH.Census.Group.Heat.Motion.Passage
