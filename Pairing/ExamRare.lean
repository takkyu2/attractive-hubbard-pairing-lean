module

public import Pairing.ExamSum
public import Pairing.ExamLive
public import Pairing.LaneMark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use witnesses on the original positive samples rather than on the recorded values -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Album
variable [Fintype J] (A : Album C J)

def stock (b c : ℝ) (j : J) (r : (A.L j).Perm) (f : (A.L j).Paths) (z : C) :=
  supply ((A.L j).picked ((A.P j).pin b c (r,shut _,f))) (A.L j).d (shut _) r z

def marks (b c H : ℝ) (ρ : C → C → ℕ) (a : ℝ) :=
  ∃ (P : ∀ j, (A.L j).Perm → (A.L j).Paths → Spot C → Prop) (k : ℕ),
    (∀ j r f s, P j r f s → s.1 < k) ∧
    (∀ j r f z, A.cost j r f ≠ 0 → A.stock b c j r f z < H → ∃ i, P j r f (i,z)) ∧
    (∀ U, pack ρ U → A.sum (fun j r f => bit (∀ s ∈ U, P j r f s)) ≤ A.mass * Veil.fee a U)

namespace Fits
variable {A} (T : A.Fits u v p ρ B k N D b a c ξ)

variable {H : ℝ}

theorem marks (h : A.marks b c H ρ q) : T.sheet.marks H ρ q := by
  obtain ⟨P,d,hb,hf,hu⟩ := h
  apply T.sheet.certify (k := d) (fun j => P j.1) (fun j => hb j.1)
  · intro j r f z hc hs
    refine hf _ _ _ _ (T.live j r f hc).1 ?_
    unfold Sheet.short at hs
    rw [T.picked j r f hc] at hs
    exact hs
  intro U hp
  rw [T.mass]
  exact (T.sum (fun j r f => bit (∀ s ∈ U, P j r f s))).le.trans (hu U hp)

end Fits
end Album
end AH.Fibre.Lane
