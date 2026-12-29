module

public import Pairing.BinRead

/-! # Consecutive pins of opposite value, detected from the record alone -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C : Type} (F : J → C) (c : C) (b : Bin n) (R : Tape n J)
  (j : J)

structure Switch (p : Bool) (l r : ℕ) : Prop where
  left : b.marks R j l p
  right : b.marks R j r (!p)
  ordered : l < r
  gap : ∀ k q, b.marks R j k q → k ≤ l ∨ r ≤ k

def toggles := ∃ p l r, Switch b R j p l r

def room (k h : ℕ) := ∀ j, F j = c →
  (∃ l p, b.marks R j l p ∧ l < k) ∧ (∃ r q, b.marks R j r q ∧ k+h < r) ∧
  (∀ i q, b.marks R j i q → i < k ∨ k+h < i)

variable {F c b R j} {l r k h : ℕ} {p q : Bool}

theorem site_value {i : ℕ} (hp : b.marks R j i p) (hq : b.marks R j i q) : p = q := by
  have e := hp.2.symm.trans hq.2
  cases e
  rfl

theorem holds (hs : stays F c b R) (hj : F j = c) : ¬ toggles b R j := by
  rintro ⟨p,l,r,hh⟩
  obtain ⟨u,hu⟩ := hs
  have he := (hu j hj _ _ hh.left).trans (hu j hj _ _ hh.right).symm
  cases p <;> contradiction

def marked (b : Bin n) (R : Tape n J) (j : J) :=
  (range b.len).filter fun i => ∃ q, b.marks R j i q

theorem ends (hl : ∃ l p, b.marks R j l p ∧ l < k)
    (hr : ∃ r q, b.marks R j r q ∧ k+h < r)
    (hx : ∀ i q, b.marks R j i q → i < k ∨ k+h < i) :
    ∃ l r p q, b.marks R j l p ∧ b.marks R j r q ∧ l < k ∧ k+h < r ∧
      ∀ i q, b.marks R j i q → i ≤ l ∨ r ≤ i := by
  let L := (marked b R j).filter fun i => i < k
  let P := (marked b R j).filter fun i => k+h < i
  have hm (i q) (hi : b.marks R j i q) : i ∈ marked b R j :=
    mem_filter.mpr ⟨mem_range.mpr hi.1,q,hi⟩
  obtain ⟨l,p,hp,hl⟩ := hl
  obtain ⟨r,q,hq,hr⟩ := hr
  have hL : L.Nonempty := ⟨l,mem_filter.mpr ⟨hm _ _ hp,hl⟩⟩
  have hP : P.Nonempty := ⟨r,mem_filter.mpr ⟨hm _ _ hq,hr⟩⟩
  obtain ⟨hl',h₁⟩ := mem_filter.mp (max'_mem L hL)
  obtain ⟨hr',h₂⟩ := mem_filter.mp (min'_mem P hP)
  obtain ⟨p',hp'⟩ := (mem_filter.mp hl').2
  obtain ⟨q',hq'⟩ := (mem_filter.mp hr').2
  refine ⟨_,_,_,_,hp',hq',h₁,h₂,?_⟩
  intro i q hi
  rcases hx i q hi with hi'|hi'
  · exact Or.inl (le_max' _ _ (mem_filter.mpr ⟨hm _ _ hi,hi'⟩))
  exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hm _ _ hi,hi'⟩))

theorem surrounds {u v : Bool} (hs : Switch b R j p l r)
    (hk : ∀ i q, b.marks R j i q → i < k ∨ k+h < i)
    (ha : ∀ i q, b.marks R j i q → q = if i < k then u else v) :
    l < k ∧ k+h < r ∧ p = u ∧ (!p) = v := by
  have h₁ := ha _ _ hs.left
  have h₂ := ha _ _ hs.right
  have he : p ≠ !p := by cases p <;> decide
  have hl := hs.ordered
  rcases hk _ _ hs.left with h₃|h₃
  · rw [ite_eq_left h₃] at h₁
    rcases hk _ _ hs.right with h₄|h₄
    · rw [ite_eq_left h₄] at h₂
      exact (he (h₁.trans h₂.symm)).elim
    rw [ite_eq_right (by omega)] at h₂
    exact ⟨h₃,h₄,h₁,h₂⟩
  rw [ite_eq_right (by omega)] at h₁ h₂
  exact (he (h₁.trans h₂.symm)).elim

theorem same_interval {l' r' : ℕ} (hp : Switch b R j p l r) (hq : Switch b R j q l' r')
    (h₁ : l < k) (h₂ : k < r) (h₃ : l' < k) (h₄ : k < r') :
    l = l' ∧ r = r' ∧ p = q := by
  have h₅ := hp.gap _ _ hq.left
  have h₆ := hp.gap _ _ hq.right
  have h₇ := hq.gap _ _ hp.left
  have h₈ := hq.gap _ _ hp.right
  obtain rfl : l = l' := by omega
  exact ⟨rfl,by omega,site_value hp.left hq.left⟩

end AH.Census.Group
