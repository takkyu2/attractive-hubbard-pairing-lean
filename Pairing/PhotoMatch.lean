module

public import Pairing.PhotoFilm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single common interior suffices for all affected observations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "ℛ₂" => finePins I T'
local notation "K₁" => Tiled ℛ M A
local notation "K₂" => Tiled ℛ₂ M' A'
local notation "𝓒" => Set.range (position M A)
local notation "𝓒₂" => Set.range (position M' A')
local notation "h₄" => short T A L
local notation "h₅" => short T' A' L

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

local notation "ℬ" => affected δ T T' L
local notation "ℱ" => film δ T T' A A'

variable [Fintype σ] [Fintype τ]

structure Matched (δ : I → X) (T T' : Record X (side n)) (M M' : SqR (Node X I (side n)))
    (A : σ → Block X I n) (A' : τ → Block X I n) (L : ℕ) : Prop where
  left : Tiled (finePins I T) M A
  right : Tiled (finePins I T') M' A'
  size : short T A L
  size' : short T' A' L
  loss : (occupiedSteps T).card ≤ L
  clock : sameClock T T'
  same : Set.range (position M A) = Set.range (position M' A')
  covers : ∀ x u, affected δ T T' L x u → gate I x u ∈ Set.range (position M A)

local notation "𝓜" => Matched δ T T' M M' A A' L

omit [Fintype σ] [Fintype τ] in
theorem matched {χ : Node X I (side n) → ℝ} {k : ℕ}
    (h : K₁) (h' : K₂) (hl : h₄) (hl' : h₅) (ht : z₀) (hs : 0 < L)
    (g : sameClock T T') (hc : 𝓒 = 𝓒₂) (hv : changesIn I T T' χ)
    (hp : deep δ T (origin M A) (position M A) L k χ) : 𝓜 :=
  ⟨h,h',hl,hl',ht,g,hc,fun _ _ hx => column_of_deep ht hs g hv hp hx⟩

theorem Matched.limited (m : 𝓜) : Limited δ T T' L ℱ :=
  Photo.limited m.left m.right m.size m.size' m.clock fun _ _ =>
    local_read m.left m.right m.loss m.size m.size' m.clock m.same

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}
local notation "𝒜" => display e I F c S D T L
local notation "𝒜₂" => display e I F c S D T' L

def inspects (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (T T' : Record X (side n)) :=
  ∀ x v, Wire.zIndex n v ∈ S → switched T T' x v → Field.Interior e δ F c x

omit [Fintype σ] [Fintype τ] in
theorem Matched.agree (m : 𝓜) (hc : inspects e δ F c S T T')
    (hu : inside S L u) (hx : ℬ x u) :
    agrees T T A 𝒜 x u ∧ agrees T' T' A' 𝒜₂ x u := by
  have h₁ := m.covers _ _ hx
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨v,hv,hs⟩ := conflict m.clock hy
  have hw := he.present (hc y v (hu _ hv) hs)
  exact ⟨restrict_read m.left m.loss m.size (fun _ => h₁) hw hu,
    restrict_read m.right (occupied m.clock ▸ m.loss) m.size'
      (fun _ => m.same.subset h₁) hw hu⟩

end Photo
end AH.Census.Group
