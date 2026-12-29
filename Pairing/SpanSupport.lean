module

public import Pairing.SpanRows

/-! # No coupling through pinned difference rows across either boundary -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock

variable {n : ℕ} {X : Type} {R : Pins n X} {u v : Grid n X}

theorem by_site (h : u.2 ≠ v.2) : backbone R u v = 0 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change x ≠ y at h
  simp [backbone,spike,free_entry,h]

theorem previous (hn : v.1 ≠ 0) (he : backbone R u v ≠ 0) :
    u.2 = v.2 ∧ (u.1 = v.1 ∨ u.1.val+1 = v.1.val) := by
  have hs : u.2 = v.2 := of_not_not fun h => he (by_site h)
  refine ⟨hs,?_⟩
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change j ≠ 0 at hn
  by_contra! hh
  apply he
  simp only at hh
  simp [backbone,spike,free_entry,diff,turn,step,hn,hh.1,
    show i.val+1 ≠ j.val from hh.2]

namespace Span

variable (s : Span n X) (p q : Bool)

def owns (u : Grid n X) :=
  (p = false ∧ u = s.left) ∨ (q = true ∧ u = s.right) ∨
  ∃ i : Fin s.len, u = s.pos i.castSucc

theorem quiet_owns (i : s.Idx) : s.owns p p (s.origin p i) := by
  cases p
  · refine Fin.cases ?_ (fun k => ?_) i
    · exact .inl ⟨rfl,s.before_zero⟩
    exact .inr (.inr ⟨k,s.before_succ k⟩)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · exact .inr (.inl ⟨rfl,s.pos_last⟩)
  exact .inr (.inr ⟨k,rfl⟩)

theorem owns_origin (hu : s.owns p p u) : ∃ i, u = s.origin p i := by
  rcases hu with ⟨rfl,h⟩|⟨rfl,h⟩|⟨i,rfl⟩
  · exact ⟨0,h.trans s.before_zero.symm⟩
  · exact ⟨_,h.trans s.pos_last.symm⟩
  exact ⟨_,(s.core_origin p i).symm⟩

variable {s p q}

theorem BoundedBy.inside (h : s.BoundedBy R p q) (hu : s.owns p q u)
    (hv : ∀ i, s.pos i ≠ v) : backbone R u v = 0 := by
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,rfl⟩
  · simp [h.void,spike,hv]
  · rw [← s.pos_last,h.full]
    exact ite_eq_right (hv _)
  simp [h.body,spike,hv]

theorem BoundedBy.outside (h : s.BoundedBy R p q) (hu : ¬s.owns p q u)
    (i : s.Idx) : backbone R u (s.pos i) = 0 := by
  by_contra he
  have hl := (s.loc i).1
  have hr := (s.loc i).2
  have hn : s.time i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hl)
  obtain ⟨hs,hp⟩ := previous (v := s.pos i) hn he
  rcases u with ⟨t,x⟩
  change x = s.site at hs
  subst x
  change t = s.time i ∨ t.val+1 = (s.time i).val at hp
  by_cases ht : t = s.lo
  · subst t
    cases p
    · exact hu (.inl ⟨rfl,rfl⟩)
    rw [backbone_full _ h.first] at he
    exact he (ite_eq_right (s.left_ne i))
  by_cases ht' : t = s.hi
  · subst t
    cases q
    · have hh : s.time i = s.hi := by omega
      rw [backbone_empty _ h.last,pos,hh] at he
      have hz : s.hi ≠ 0 := hh ▸ hn
      simp [free_entry,diff,turn,step,hz,spike] at he
    exact hu (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨k,rfl⟩ := (s.active_iff t).mpr (by omega)
  exact hu (.inr (.inr ⟨k,rfl⟩))

end Span
end AH.Wick.Clock
