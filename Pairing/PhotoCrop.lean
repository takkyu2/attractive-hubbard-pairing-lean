module

public import Pairing.PhotoMatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An observed band agrees with the true change throughout its interior -/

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

local notation "ℱ" => film δ T T' A A'

local notation "𝓜" => Matched δ T T' M M' A A' L

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}
local notation "𝒜" => display e I F c S D T L
local notation "𝒜₂" => display e I F c S D T' L
local notation "𝓩" => film δ T T' 𝒜 𝒜₂

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

structure Crop (δ : I → X) (T T' : Record X (side n)) (L : ℕ)
    (W : Film X n) (S : Finset (Coord n)) (V : Film X n) : Prop where
  limited : Limited δ T T' L V
  exactAt : ∀ u, inside S L u →
    (∀ x, W.one x u = V.one x u) ∧ (∀ r, W.two r u = V.two r u)
  off : ∀ u, Wire.zIndex n u ∉ S →
    (∀ x, V.one x u = 0) ∧ (∀ r, V.two r u = 0)

theorem bond_same (h : K₁) (h' : K₂) (g : sameClock T T') {r : X × X}
    (hx : agrees T T' A A' r.1 u) (hy : agrees T T' A A' r.2 u) :
    bond δ T A r u = bond δ T' A' r u := by
  rw [bond,bond,same_shared h h' g hx hy]

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem zero_both {a b : ℝ} {H : Prop} (ha : a ≠ 0 → H) (hb : b ≠ 0 → H)
    (he : H → a = b) : a = b := by
  by_cases h : H
  · exact he h
  exact (of_not_not fun hn => h (ha hn) : a = 0).trans
    (of_not_not fun hn => h (hb hn)).symm

variable [Fintype B]

theorem Matched.crop (m : 𝓜) (hc : inspects e δ F c S T T')
    (a : Scan e δ F c S D T K L h) (b : Scan e δ F c S D T' K' L h) :
    Crop δ T T' L ℱ S 𝓩 := by
  have ha := a.tiled (t := 0) (U := 0) (μ := 0) (β := 0)
  have hb := b.tiled (t := 0) (U := 0) (μ := 0) (β := 0)
  have hv : Limited δ T T' L 𝓩 :=
    Photo.limited ha hb a.tile_size b.tile_size m.clock fun _ _ =>
      restricted_read m.loss m.clock
  refine ⟨hv,?_,?_⟩
  · intro u hu
    have h₀ : sameClock T T := fun _ _ => Iff.rfl
    have h₁ : sameClock T' T' := fun _ _ => Iff.rfl
    constructor
    · intro x
      apply zero_both (m.limited.first x u) (hv.first x u)
      intro hx
      obtain ⟨hx,hx'⟩ := m.agree (D := D) hc hu hx
      exact congrArg₂ (· - ·) (same_day m.right hb h₁ hx') (same_day m.left ha h₀ hx)
    intro r
    apply zero_both (m.limited.both r u) (hv.both r u)
    rintro ⟨hx,hy⟩
    obtain ⟨hx,hx'⟩ := m.agree (D := D) hc hu hx
    obtain ⟨hy,hy'⟩ := m.agree (D := D) hc hu hy
    exact congrArg₂ (· - ·) (bond_same (δ := δ) (r := r) m.right hb h₁ hx' hy')
      (bond_same (δ := δ) (r := r) m.left ha h₀ hx hy)
  intro u hu
  exact ⟨fun _ => sub_eq_zero.mpr (same_day ha hb m.clock (outside hu)).symm,
    fun _ => two_zero ha hb m.clock (outside hu) (outside hu)⟩

end Photo
end AH.Census.Group
