module

public import Pairing.PhotoCrop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the stages that can straddle a time cut -/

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
local notation "𝓥" => Fin (side n)

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

def settled (S : Finset (Coord n)) (L : ℕ) (u : 𝓥) :=
  ∀ v, near L u v → (Wire.zIndex n v ∈ S ↔ Wire.zIndex n u ∈ S)

def border (S : Finset (Coord n)) (L : ℕ) := univ.filter fun u => ¬ settled S L u

def straight (S : Finset (Coord n)) :=
  ∃ a b : ℕ, ∀ u : 𝓥, Wire.zIndex n u ∈ S ↔ a ≤ u.val ∧ u.val < b

theorem same_side (hu : u ∉ border S L) : settled S L u :=
  of_not_not fun he => hu (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem border_size (hs : straight S) (L : ℕ) : (border S L).card ≤ 20*L := by
  obtain ⟨a,b,hs⟩ := hs
  let B (a : ℕ) := Ico (a-5*L) (a+5*L)
  have hl (a : ℕ) : (B a).card ≤ 10*L := by
    unfold B
    rw [Nat.card_Ico]
    omega
  have h : (border S L).image Fin.val ⊆ B a ∪ B b := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_contra he
    apply (mem_filter.mp hi).2
    intro k hk
    simp only [mem_union,B,mem_Ico] at he
    rw [hs,hs]
    unfold near at hk
    omega
  have hh := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (hl a) (hl b)))
  rw [card_image_of_injective _ Fin.val_injective] at hh
  omega

def rim (S S' : Finset (Coord n)) (L : ℕ) := border S L ∪ border S' L

theorem rim_size (hs : straight S) (hs' : straight S') (L : ℕ) : (rim S S' L).card ≤ 40*L :=
  (card_union_le _ _).trans ((Nat.add_le_add (border_size hs L) (border_size hs' L)).trans
    (by omega))

theorem cases_off (hu : u ∉ rim S S' L) (hd : Disjoint S S') :
    inside S L u ∧ Wire.zIndex n u ∉ S' ∨ inside S' L u ∧ Wire.zIndex n u ∉ S ∨
    (∀ v, near L u v → Wire.zIndex n v ∉ S ∪ S') := by
  have h := same_side (show u ∉ border S L from fun he => hu (mem_union_left _ he))
  have h' := same_side (show u ∉ border S' L from fun he => hu (mem_union_right _ he))
  by_cases he : Wire.zIndex n u ∈ S
  · exact .inl ⟨fun _ hv => (h _ hv).mpr he,disjoint_left.mp hd he⟩
  by_cases he' : Wire.zIndex n u ∈ S'
  · exact .inr (.inl ⟨fun _ hv => (h' _ hv).mpr he',he⟩)
  exact .inr (.inr fun _ hv hm => (mem_union.mp hm).elim
    (fun hh => he ((h _ hv).mp hh)) (fun hh => he' ((h' _ hv).mp hh)))

end Photo
end AH.Census.Group
