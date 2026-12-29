module

public import Pairing.Model
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # A finite simple path in a directed system of tight inequalities -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Potential
open Function


variable {X E : Type} {x y z : X} {a : E} {S T : Finset E}
  {d : E → ℤ} {f : X → ℤ} {P : X → Prop}

structure Graph (X E : Type) where
  src : E → X
  dst : E → X

namespace Graph
variable {H : Graph X E} {Q : E → Prop}

inductive Trail (H : Graph X E) (Q : E → Prop) (y : X) : X → Finset E → Prop
  | nil : Trail H Q y y ∅
  | cons {a : E} {S : Finset E} : Q a → Trail H Q y (H.dst a) S → H.src a ≠ y →
      (∀ b ∈ S, H.src b ≠ H.src a) → Trail H Q y (H.src a) (insert a S)

def reaches (H : Graph X E) (Q : E → Prop) (x y : X) := ∃ S, H.Trail Q y x S

theorem reaches.refl (x : X) : H.reaches Q x x := ⟨∅,.nil⟩

theorem Trail.suffix (h : H.Trail Q y x S) : ∀ a ∈ S, H.reaches Q (H.src a) y := by
  induction h with
  | nil => simp
  | @cons b T hb ht he hn ih =>
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨_,.cons hb ht he hn⟩
    exact ih a ha

theorem reaches.more (h : H.reaches Q (H.dst a) y) (ha : Q a) :
    H.reaches Q (H.src a) y := by
  by_cases he : H.src a = y
  · rw [he]; exact .refl _
  obtain ⟨S,hs⟩ := h
  by_cases hn : ∀ b ∈ S, H.src b ≠ H.src a
  · exact ⟨_,.cons ha hs he hn⟩
  push Not at hn
  obtain ⟨b,hb,he⟩ := hn
  rw [← he]
  exact hs.suffix b hb

theorem reaches.trans (h : H.reaches Q x y) (hh : H.reaches Q y z) :
    H.reaches Q x z := by
  obtain ⟨S,hs⟩ := h
  induction hs with
  | nil => exact hh
  | cons ha _ _ _ ih => exact ih.more ha

theorem reaches.single (h : Q a) : H.reaches Q (H.src a) (H.dst a) :=
  (reaches.refl _).more h

theorem Trail.no_end (h : H.Trail Q y x S) : ∀ a ∈ S, H.src a ≠ y := by
  induction h with
  | nil => simp
  | cons _ _ he _ ih =>
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact he
    exact ih a ha

theorem Trail.cost (h : H.Trail Q y x S)
    (hc : ∀ e, Q e → d e ≤ f (H.src e) - f (H.dst e)) :
    ∑ e ∈ S, d e ≤ f x - f y := by
  induction h with
  | nil => simp
  | @cons a S ha _ _ hn ih =>
    rw [sum_insert (fun h => hn a h rfl)]
    linarith [hc a ha]

end Graph
end AH.Potential
