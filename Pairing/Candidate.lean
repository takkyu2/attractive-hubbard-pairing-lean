module

public import Pairing.WholeWindow
public import Pairing.Regularity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The complete set of admissible windows for one local hop -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Renewal

variable {n : ℕ} {J C : Type} (b : Bin n) (R : Tape n J) (j k : J) (h : ℕ)

def choices := (range b.len).filter (available b R j k h)
def lengthAt (i : ℕ) := span (pairRing b R j k) b.len (i+1)
def squared := ∑ i ∈ choices b R j k h, (lengthAt b R j k i:ℝ)^2

variable {b R j k h} {i l r l' r' : ℕ} {F : J → C} {c : C} {L : ℕ}

theorem choice_iff : i ∈ choices b R j k h ↔ available b R j k h i := by
  refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨?_,hi⟩⟩
  obtain ⟨l,r,l',r',hw,he,ht⟩ := hi
  rw [mem_range]
  have := hw.a.bound
  omega

theorem choice_length (hi : i ∈ choices b R j k h) : h+1 ≤ lengthAt b R j k i := by
  obtain ⟨l,r,l',r',hw,rfl,ht⟩ := choice_iff.mp hi
  rw [lengthAt,hw.length]
  omega

theorem price_chosen (b : Bin n) (R : Tape n J) (j k : J) (h : ℕ) :
    squared b R j k h = includedMass (available b R j k h) (pairRing b R j k)
      (span (pairRing b R j k) b.len) b.len := by
  rw [squared,choices,sum_filter,includedMass]
  apply sum_congr rfl
  intro i _
  rw [taken]
  by_cases ha : available b R j k h i
  · obtain ⟨l,r,l',r',hw,he,_⟩ := ha
    rw [← he,Renewal.segment,ite_eq_left hw.hit.1,lengthAt]
  rw [ite_eq_right ha,ite_eq_right ha]

theorem trim (hf : frequent F c b R L) (hj : F j = c) (hk : F k = c) (h : ℕ) :
    squared b R j k h ≤ Renewal.power (hits b R j k) ∧
    Renewal.power (hits b R j k) - squared b R j k h ≤ 16*(L:ℝ)^2+h*b.len := by
  rw [hits_clock,price_chosen]
  have hh := discard (span_zero _ _) (fun i hi => span_step _ hi)
    (fun i _ => union_span hf hj k i) (whole hf hj hk h)
  refine ⟨hh.1,hh.2.trans (le_of_eq ?_)⟩
  push_cast
  ring

variable {X I : Type} [AddCommGroup X] {e : J ↪ X} {δ : I → X}

theorem regularBin.chosen (hb : regularBin e δ F c b R h) (hs : Simple δ)
    (hj : interior e δ F c j) {p : Bool} (hm : Switch b R j p l r) :
    ∃ k l' r', F k = c ∧ k ≠ j ∧ Switch b R k (!p) l' r' ∧
      max l l' ∈ choices b R j k h ∧
      lengthAt b R j k (max l l') = min r r' - max l l' ∧
      ∃ a : Arc X I, e j = dst δ a ∧ e k = src δ a := by
  obtain ⟨k,l',r',hk,hn,hm',ht,he,_⟩ := hb.partner hs hj hm
  have hw : Window b R j k l r l' r' := ⟨hm.interval,hm'.interval,by omega⟩
  exact ⟨k,l',r',hk,hn,hm',choice_iff.mpr ⟨_,_,_,_,hw,rfl,ht.le⟩,hw.length,he⟩

end AH.Census.Group
