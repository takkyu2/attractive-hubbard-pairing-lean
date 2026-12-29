module

public import Pairing.SpanMove

/-! # The two-interval core as an exact submatrix plus directed internal links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} {R : Pins n X} {s d : Span n X}

theorem Span.block_zero (ha : s.BoundedBy R false true) (hb : d.BoundedBy R true false)
    (hne : s.Apart d) :
    (backbone R).submatrix (s.paired d) (s.column d) =
      unitMove (m := s.len) (n := d.len) 0 := by
  have cross (i : s.Idx) (j : d.Idx) : backbone R (s.pos i) (d.pos j) = 0 := by
    refine ha.inside ?_ (fun k => Span.separate hne k j)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact .inr (.inl ⟨rfl,s.pos_last⟩)
    exact .inr (.inr ⟨k,rfl⟩)
  have back (i : Fin d.len) (j : s.Idx) : backbone R (d.pos i.castSucc) (s.pos j) = 0 :=
    hb.inside (.inr (.inr ⟨i,rfl⟩)) (fun k => (Span.separate hne j k).symm)
  have corner (j : d.Idx) : backbone R s.left (d.pos j) = 0 :=
    ha.inside (.inl ⟨rfl,rfl⟩) (fun k => Span.separate hne k j)
  ext (i|i) (j|j)
  · simpa [unitMove,clamp,junction,Span.paired,Span.column] using ha.filled i j
  · simp [unitMove,clamp,junction,Span.paired,Span.column,
      cross i j]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.submatrix_apply,Span.paired_last,Span.column,Sum.elim_inl,ha.void,
        s.spike_pos,unitMove,clamp,Matrix.updateRow_self,Pi.smul_apply,smul_eq_mul,
        Pi.single_apply,Sum.inl.injEq]
      split_ifs <;> simp_all
    simp [Span.paired_body,Span.column,unitMove,clamp,junction,
      back k j]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [Span.paired_last,Span.column,unitMove,clamp,
      corner j]
  simp only [Matrix.submatrix_apply,Span.paired_body,Span.column,Sum.elim_inr,hb.body,
    d.spike_pos,unitMove,clamp,updateRow_ne (by simp : Sum.inr k.castSucc ≠
      (Sum.inr (Fin.last _) : Joined s.len d.len)),junction,fromBlocks_apply₂₂,
    Matrix.sub_apply,Matrix.one_apply,step,Matrix.of_apply]
  simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]

variable {a b : ℕ}

def directed (H : Matrix (Fin (a+1)) (Fin (b+1)) ℝ) : SqR (Joined a b) :=
  fromBlocks 0 H 0 0

theorem unit_add (H : Matrix (Fin (a+1)) (Fin (b+1)) ℝ) :
    unitMove 0 + directed H = unitMove H := by
  ext (i|i) (j|j) <;> simp [unitMove,directed,clamp,junction,Matrix.updateRow_apply]

theorem Span.block (ha : s.BoundedBy R false true) (hb : d.BoundedBy R true false)
    (hne : s.Apart d) (H : Matrix s.Idx d.Idx ℝ) :
    (backbone R).submatrix (s.paired d) (s.column d) + directed H = unitMove H := by
  rw [Span.block_zero ha hb hne,unit_add]

theorem Span.block_det (ha : s.BoundedBy R false true) (hb : d.BoundedBy R true false)
    (hne : s.site ≠ d.site) (H : Matrix s.Idx d.Idx ℝ) :
    ((backbone R).submatrix (s.paired d) (s.column d) + directed H).det = overlap H := by
  rw [Span.block ha hb (Or.inl hne),move_det]

end AH.Wick.Clock
