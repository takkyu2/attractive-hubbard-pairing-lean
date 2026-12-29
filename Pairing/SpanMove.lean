module

public import Pairing.SpanSupport
public import Pairing.Junction

/-! # Embeddings of the surplus and deficit intervals into the physical grid -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Span

variable {n : ℕ} {X : Type} (s d : Span n X)

abbrev JoinedIdx := Joined s.len d.len

def column : JoinedIdx s d → Grid n X := Sum.elim s.pos d.pos

def paired : JoinedIdx s d → Grid n X :=
  Sum.elim s.pos (fun j => if j = Fin.last d.len then s.left else d.pos j)

/-- A forced cut can have the same spatial site at both ends.  Consecutive
intervals are allowed to share their separating pin. -/
def Apart : Prop := s.site ≠ d.site ∨ s.hi ≤ d.lo ∨ d.hi ≤ s.lo

variable {s d} {R : Pins n X}

theorem BoundedBy.apart (ha : s.BoundedBy R false true) (hb : d.BoundedBy R true false) :
    s.Apart d := by
  by_cases hx : s.site = d.site
  · right
    rcases lt_trichotomy s.lo d.lo with h|h|h
    · exact Or.inl (le_of_not_gt fun he => ha.middle d.lo h he true (hx.symm ▸ hb.first))
    · have hs : R s.lo = some (s.site,false) := ha.first
      have hd : R d.lo = some (d.site,true) := hb.first
      rw [h,hd] at hs
      exact (Bool.false_ne_true (Prod.mk.inj (Option.some.inj hs)).2.symm).elim
    exact Or.inr (le_of_not_gt fun he => hb.middle s.lo h he false (hx ▸ ha.first))
  exact Or.inl hx

variable (hne : s.Apart d)
include hne

theorem separate (i : s.Idx) (j : d.Idx) : s.pos i ≠ d.pos j :=
  by
    intro h
    have hx : s.site = d.site := congrArg Prod.snd h
    have he : s.time i = d.time j := congrArg Prod.fst h
    have := s.loc i
    have := d.loc j
    rcases hne with h₀|h₀|h₀
    · exact h₀ hx
    · omega
    · omega

theorem separate_left (j : d.Idx) (hj : j ≠ Fin.last d.len) : s.left ≠ d.pos j := by
  intro h
  have hx : s.site = d.site := congrArg Prod.snd h
  have he : s.lo = d.time j := congrArg Prod.fst h
  have ht : d.time j < d.hi := by
    refine lt_of_le_of_ne (d.loc j).2 fun h' => hj (d.inj ?_)
    exact h'.trans (congrArg Prod.fst d.pos_last).symm
  have := (d.loc j).1
  have := s.lt
  rcases hne with h₀|h₀|h₀
  · exact h₀ hx
  · omega
  · omega

theorem column_inj : Function.Injective (column s d) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (s.pos_inj he)
  · exact (separate hne _ _ he).elim
  · exact (separate hne _ _ he.symm).elim
  exact congrArg Sum.inr (d.pos_inj he)

theorem paired_inj : Function.Injective (paired s d) := by
  rintro (i|i) (j|j) he <;> simp only [paired,Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg Sum.inl (s.pos_inj he)
  · split at he
    · exact (s.left_ne i he.symm).elim
    exact (separate hne _ _ he).elim
  · split at he
    · exact (s.left_ne j he).elim
    exact (separate hne _ _ he.symm).elim
  split_ifs at he with hi hj
  · rw [hi,hj]
  · exact (separate_left hne _ hj he).elim
  · exact (separate_left hne _ hi he.symm).elim
  exact congrArg Sum.inr (d.pos_inj he)

omit hne

theorem paired_owns (i : JoinedIdx s d) :
    s.owns false true (paired s d i) ∨ d.owns true false (paired s d i) := by
  cases i with
  | inl j =>
    left
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact .inr (.inl ⟨rfl,s.pos_last⟩)
    exact .inr (.inr ⟨k,rfl⟩)
  | inr j =>
    simp only [paired,Sum.elim_inr]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [ite_eq_left rfl]
      exact .inl (.inl ⟨rfl,rfl⟩)
    rw [ite_eq_right (Fin.castSucc_ne_last k)]
    exact .inr (.inr (.inr ⟨k,rfl⟩))

theorem owns_paired {u : Grid n X} (hu : s.owns false true u ∨ d.owns true false u) :
    ∃ i, u = paired s d i := by
  rcases hu with (⟨_,rfl⟩|⟨_,rfl⟩|⟨i,rfl⟩)|(⟨h,_⟩|⟨h,_⟩|⟨i,rfl⟩)
  · exact ⟨Sum.inr (Fin.last _),by simp [paired]⟩
  · exact ⟨Sum.inl (Fin.last _),s.pos_last.symm⟩
  · exact ⟨Sum.inl i.castSucc,rfl⟩
  · contradiction
  · contradiction
  exact ⟨Sum.inr i.castSucc,by simp [paired]⟩

theorem paired_last (s d : Span n X) :
    paired s d (.inr (Fin.last _)) = s.left := by simp [paired]

theorem paired_body (s d : Span n X) (j : Fin d.len) :
    paired s d (.inr j.castSucc) = d.pos j.castSucc := by simp [paired]

end AH.Wick.Clock.Span
