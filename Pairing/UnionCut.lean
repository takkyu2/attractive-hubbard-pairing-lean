module

public import Pairing.TrialUnion
public import Pairing.RunLength
public import Pairing.RunIndex

/-! # Physical pin intervals and the union-gap geometry on a bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Renewal

variable {n : ℕ} {J C : Type} (b : Bin n) (R : Tape n J) (j k : J)

def ringsAt (i : ℕ) := ∃ p, b.marks R j i p
def pairRing (i : ℕ) := ringsAt b R j i ∨ ringsAt b R k i

theorem hits_clock : hits b R j k = clock (pairRing b R j k) b.len := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [hits,checkPair,clock,pairRing,decide_eq_true_eq,
    ringsAt,Bin.marks,i.isLt,true_and,present_iff]
  rfl

structure Interval (l r : ℕ) : Prop where
  left : ringsAt b R j l
  right : ringsAt b R j r
  lt : l < r
  empty : ∀ i, ringsAt b R j i → i ≤ l ∨ r ≤ i

structure Window (l r l' r' : ℕ) : Prop where
  a : Interval b R j l r
  d : Interval b R k l' r'
  pos : max l l' < min r r'

def available (h i : ℕ) := ∃ l r l' r', Window b R j k l r l' r' ∧
  max l l' = i ∧ i+h+1 ≤ min r r'

variable {b R j k} {l r l' r' i h : ℕ} {F : J → C} {c : C} {L : ℕ}

theorem Switch.interval {p : Bool} (hh : Switch b R j p l r) : Interval b R j l r :=
  ⟨⟨_,hh.left⟩,⟨_,hh.right⟩,hh.ordered,fun _ ⟨_,hi⟩ => hh.gap _ _ hi⟩

theorem Interval.bound (hw : Interval b R j l r) : r < b.len :=
  hw.right.choose_spec.1

theorem Window.hit (hw : Window b R j k l r l' r') :
    pairRing b R j k (max l l') ∧ pairRing b R j k (min r r') := by
  constructor
  · rcases le_total l l' with ha|ha
    · rw [max_eq_right ha]; exact .inr hw.d.left
    rw [max_eq_left ha]; exact .inl hw.a.left
  rcases le_total r r' with ha|ha
  · rw [min_eq_left ha]; exact .inl hw.a.right
  rw [min_eq_right ha]; exact .inr hw.d.right

theorem Window.length (hw : Window b R j k l r l' r') :
    span (pairRing b R j k) b.len (max l l' + 1) = min r r' - max l l' := by
  have hp := hw.pos
  have ht := hw.a.bound
  have he := Renewal.first (i := max l l'+1) hp (lt_of_le_of_lt (min_le_left ..) ht) hw.hit.2
  unfold span
  rcases end_mem (pairRing b R j k) b.len (max l l'+1) with hg|⟨t,_,hh,hg,hf⟩
  · omega
  rcases hg with hj|hk
  · have := hw.a.empty t hj
    omega
  have := hw.d.empty t hk
  omega

theorem union_span (hf : frequent F c b R L) (hj : F j = c) (k : J) (i : ℕ) :
    span (pairRing b R j k) b.len i ≤ 2*L := by
  by_cases hi : i + 2*L ≤ b.len
  · obtain ⟨l,p,h₁,h₂,h₃⟩ := hf j hj i hi
    have hh := Renewal.first h₁ h₃.1 (show pairRing b R j k l from .inl ⟨p,h₃⟩)
    unfold span
    omega
  exact (span_le ..).trans (by omega)

end AH.Census.Group
