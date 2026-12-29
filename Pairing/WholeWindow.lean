module

public import Pairing.UnionCut
public import Pairing.RunDiscard

/-! # Every long interior renewal gap is a whole physical window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Renewal

variable {n : ℕ} {J C : Type} {b : Bin n} {R : Tape n J} {j k : J}
  {F : J → C} {c : C} {L i l r l' r' : ℕ}

theorem enclosing (hf : frequent F c b R L) (hj : F j = c)
    (hi : 2*L ≤ i+1) (hr : i+1+2*L ≤ b.len) :
    ∃ l r, Interval b R j l r ∧ l ≤ i ∧ i < r := by
  let left := (marked b R j).filter (· ≤ i)
  let right := (marked b R j).filter (i < ·)
  obtain ⟨a,p,_,ha,ha'⟩ := hf j hj 0 (by omega)
  obtain ⟨d,q,hd,_,hd'⟩ := hf j hj (i+1) hr
  have hl : left.Nonempty := ⟨a,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr ha'.1,_,ha'⟩,by omega⟩⟩
  have hr' : right.Nonempty := ⟨d,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hd'.1,_,hd'⟩,hd⟩⟩
  obtain ⟨hl₀,hl₁⟩ := mem_filter.mp (max'_mem _ hl)
  obtain ⟨hr₀,hr₁⟩ := mem_filter.mp (min'_mem _ hr')
  refine ⟨_,_,⟨(mem_filter.mp hl₀).2,(mem_filter.mp hr₀).2,lt_of_le_of_lt hl₁ hr₁,?_⟩,hl₁,hr₁⟩
  intro u hu
  have hm : u ∈ marked b R j := mem_filter.mpr ⟨mem_range.mpr hu.choose_spec.1,hu⟩
  rcases le_or_gt u i with h|h
  · exact .inl (le_max' _ _ (mem_filter.mpr ⟨hm,h⟩))
  exact .inr (min'_le _ _ (mem_filter.mpr ⟨hm,h⟩))

theorem Interval.unique (h₁ : Interval b R j l r) (h₂ : Interval b R j l' r')
    (ha : l ≤ i) (hb : i < r) (hc : l' ≤ i) (hd : i < r') :
    l = l' ∧ r = r' := by
  have := h₁.empty _ h₂.left
  have := h₁.empty _ h₂.right
  have := h₂.empty _ h₁.left
  have := h₂.empty _ h₁.right
  omega

theorem Window.unique (hw : Window b R j k l r l' r')
    {u v u' v'} (hg : Window b R j k u v u' v') (he : max l l' = max u u') :
    l = u ∧ r = v ∧ l' = u' ∧ r' = v' := by
  have := hw.pos
  have := hg.pos
  obtain ⟨h₁,h₂⟩ := hw.a.unique (i := max l l') hg.a (by omega) (by omega) (by omega) (by omega)
  exact ⟨h₁,h₂,hw.d.unique (i := max l l') hg.d (by omega) (by omega) (by omega) (by omega)⟩

theorem whole (hf : frequent F c b R L) (hj : F j = c) (hk : F k = c) (h : ℕ) :
    keep (available b R j k h) (pairRing b R j k)
      (span (pairRing b R j k) b.len) b.len (2*L) h := by
  intro i _ hi ha hd ht
  obtain ⟨l,r,h₁,h₂,h₃⟩ := enclosing hf hj ha hd
  obtain ⟨l',r',h₄,h₅,h₆⟩ := enclosing hf hk ha hd
  have hw : Window b R j k l r l' r' := ⟨h₁,h₄,by omega⟩
  have he : max l l' = i := by
    rcases hi with hi|hi
    · have := h₁.empty _ hi
      omega
    have := h₄.empty _ hi
    omega
  have hv := hw.length
  rw [he] at hv
  exact ⟨l,r,l',r',hw,he,by omega⟩

end AH.Census.Group
