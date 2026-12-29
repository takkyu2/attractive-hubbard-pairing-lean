module

public import Pairing.WipePath

/-! # Recovering traffic clearance from endpoint observations -/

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
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒟" => (fun j => Bin.first (A j))
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝓖" => flags T A φ
variable {V : X → Prop}
local notation "𝗦" => ShadowFree δ 𝒟 𝓖 x word
local notation "𝗧" => Road δ T A φ base V

def Exposed (δ : I → X) (T : Record X (side n)) (A : B → Bin n) (φ : Node X I (side n) → ℝ)
    (base : Finset (Block X I n)) (V : X → Prop) :=
  ∀ b, b ∉ edgeTimes (first A) → ∀ x, V x → Disturbed δ T (A b) base x →
    ∃ y, Photo.adjacent δ x y ∧ varies (flags T A φ b) y

local notation "𝗨" => Exposed δ T A φ base V

theorem ShadowFree.permits (h : 𝗦) (he : 𝗨)
    (hb : ∀ b ∈ edgeTimes 𝒟, word b = none) (hv : ∀ k, V (𝒲 k)) :
    Traffic.allowed 𝗧 δ 𝒟 x word := by
  constructor
  · intro k
    apply decide_eq_false
    rintro ⟨b,⟨rfl,hp⟩|⟨rfl,hp⟩⟩
    · exact h.1 b (A b).first (by simp) false hp
    exact hp.elim (h.1 b ((A b).first+1) (by simp) true) (fun hn => hn (hv _))
  intro b hw k hk
  have hn : b ∉ edgeTimes 𝒟 := fun ha => hw (hb b ha)
  rintro (ha|ha|ha|ha)
  · exact hn ha
  · exact ha (hv _)
  · exact h.2 b hw k hk _ (.inl rfl) ha
  obtain ⟨y,hy,hy'⟩ := he b hn _ (hv _) ha
  exact h.2 b hw k hk y hy hy'

end AH.Census.Group.Heat.Motion.Passage
