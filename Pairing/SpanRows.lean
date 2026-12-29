module

public import Pairing.PinSpan
import Mathlib.Tactic.Abel

/-! # Restriction of the pinned difference to a physical interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Span

variable {n : ℕ} {X : Type} (s : Span n X) {R : Pins n X} {p q : Bool}

def before (i : s.Idx) : Grid n X := (⟨s.lo.val+i.val,by have := s.size; omega⟩,s.site)
def origin (p : Bool) (i : s.Idx) : Grid n X := if p then s.pos i else s.before i

@[simp] theorem before_zero : s.before 0 = s.left := by
  exact Prod.ext (Fin.ext rfl) rfl

@[simp] theorem before_succ (i : Fin s.len) : s.before i.succ = s.pos i.castSucc := by
  exact Prod.ext (Fin.ext (by simp only [before,pos,time,Fin.val_succ,Fin.val_castSucc]; omega)) rfl

theorem origin_inj (p : Bool) : Function.Injective (s.origin p) := by
  cases p
  · intro i j he
    have hv := congrArg (fun v => v.1.val) he
    exact Fin.ext (Nat.add_left_cancel hv)
  exact s.pos_inj

theorem core_origin (p : Bool) (i : Fin s.len) :
    s.origin p (active p i) = s.pos i.castSucc := by cases p <;> simp [origin,active]

theorem spike_pos (i j : s.Idx) : spike (s.pos i) (s.pos j) = if i = j then 1 else 0 := by
  simp only [spike,s.pos_inj.eq_iff]

variable {s}

theorem BoundedBy.body (h : s.BoundedBy R p q) (i : Fin s.len) (v : Grid n X) :
    backbone R (s.pos i.castSucc) v =
      spike (s.pos i.castSucc) v - spike (s.pos i.succ) v := by
  obtain ⟨hl,hr⟩ := s.between i
  rw [pos,backbone_free v (h.middle _ hl hr)]
  exact free_between v (k := s.time i.succ) rfl

theorem BoundedBy.void (h : s.BoundedBy R false q) (v : Grid n X) :
    backbone R s.left v = -spike (s.pos 0) v := by
  rw [left,backbone_empty v h.first,free_between (k := s.time 0) v (by simp [time])]
  unfold pos
  abel

theorem BoundedBy.full (h : s.BoundedBy R p true) (v : Grid n X) :
    backbone R (s.pos (Fin.last s.len)) v = spike (s.pos (Fin.last s.len)) v := by
  rw [pos_last]
  exact backbone_full v h.last

theorem BoundedBy.filled (h : s.BoundedBy R p true) (i j : s.Idx) :
    backbone R (s.pos i) (s.pos j) = (1 - step s.len) i j := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [h.full,s.spike_pos,Matrix.sub_apply,Matrix.one_apply,step,Matrix.of_apply,
      ite_eq_right (show ¬(Fin.last s.len).val + 1 = j.val by simp only [Fin.val_last]; omega),
      sub_zero]
  rw [h.body,s.spike_pos,s.spike_pos,Matrix.sub_apply,Matrix.one_apply,step,Matrix.of_apply]
  simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]

theorem BoundedBy.quiet (h : s.BoundedBy R p p) (i j : s.Idx) :
    backbone R (s.origin p i) (s.pos j) = segment s.len p i j := by
  cases p
  · change backbone R (s.before i) _ = _
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [before_zero,h.void,s.spike_pos]
      simp only [segment,Bool.false_eq_true,ite_false,Matrix.neg_apply,transpose_apply,
        Matrix.sub_apply,Matrix.one_apply,step,Matrix.of_apply,Fin.val_zero,Nat.succ_ne_zero,
        sub_zero,eq_comm (a := j)]
    rw [before_succ,h.body,s.spike_pos,s.spike_pos]
    exact (segment_row false k j).symm
  exact h.filled i j

end AH.Wick.Clock.Span
