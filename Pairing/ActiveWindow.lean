module

public import Pairing.CountPins
public import Pairing.Candidate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exact counting of the unmarked stages in an admissible window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X J : Type} {n : ℕ} (T : Record X (side n)) (W : Finset (Coord n))

def active := W.filter fun i => tape T i = none

theorem active_le : (active T W).card ≤ W.card := card_le_card (filter_subset ..)

theorem active_lower : W.card ≤ (active T W).card + (Sweep.occupiedSteps T).card := by
  have he : (W.filter fun i => tape T i ≠ none).card ≤ (Sweep.occupiedSteps T).card := by
    refine card_le_card_of_injOn (Wire.zIndex n).symm ?_ (Wire.zIndex n).symm.injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  unfold active
  exact (card_filter_add_card_filter_not (s := W) (p := fun i => tape T i = none)).symm.le.trans
    (Nat.add_le_add_left he _)

variable (b : Bin n) (R : Tape n J) (j k : J) (i : ℕ)

def stages := b.strip (i+1) (lengthAt b R j k i)

theorem stages_card (hi : i < b.len) : (stages b R j k i).card = lengthAt b R j k i := by
  have hh := Renewal.span_le (pairRing b R j k) b.len (i+1)
  exact b.strip_card (by unfold lengthAt; omega)

variable {b R j k} {l r l' r' : ℕ}

theorem Window.stages_eq (hw : Window b R j k l r l' r') :
    stages b R j k (max l l') =
      ((range b.len).filter fun v => l < v ∧ v ≤ r ∧ l' < v ∧ v ≤ r').image b.slot := by
  rw [stages,lengthAt,hw.length,Bin.strip]
  ext u
  have := hw.a.bound
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hv
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,rfl⟩
  intro hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hv
  exact mem_image.mpr ⟨v-(max l l'+1),mem_range.mpr (by omega),congrArg b.slot (by omega)⟩

end AH.Census.Group
