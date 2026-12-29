module

public import Pairing.Placed

/-! # Support and timestamp information at a physical tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Placed
open GibbsTrace

variable {X : Type} {n : ℕ} {R : Pins n X} (L : SqR (Grid n X))
  {P : Placed n X} (h : P.valid R)

include h

theorem witness (i : (P.tile L).Port) :
    ∃ j, backbone R (P.source L i) (P.target L j) ≠ 0 := by
  cases P with
  | quiet s p =>
    refine ⟨i,?_⟩
    change s.Idx at i
    have hh : s.BoundedBy R p p := h
    change backbone R (s.origin p i) (s.pos i) ≠ 0
    rw [hh.quiet]
    cases p <;> simp [segment,step,Function.swap]
  | move s d =>
    change Span.JoinedIdx s d at i
    change ∃ j, backbone R (s.paired d i) (s.column d j) ≠ 0
    cases i with
    | inl i =>
      refine ⟨.inl i,?_⟩
      change backbone R (s.pos i) (s.pos i) ≠ 0
      rw [h.1.filled]
      simp [step]
    | inr i =>
      refine Fin.lastCases ?_ (fun k => ?_) i
      · refine ⟨.inl 0,?_⟩
        rw [Span.paired_last,h.1.void]
        change -spike (s.pos 0) (s.pos 0) ≠ 0
        simp [spike]
      refine ⟨.inr k.castSucc,?_⟩
      rw [Span.paired_body,h.2.1.body]
      simp [Span.column,d.spike_pos,Fin.ext_iff]

theorem internal_of (i : (P.tile L).Port) (hu : R (P.source L i).1 = none) :
    (P.tile L).internal i := by
  cases P with
  | quiet s p => trivial
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i with
    | inl i => trivial
    | inr i =>
      change i ≠ Fin.last _
      rintro rfl
      change R (s.paired d (.inr (Fin.last _))).1 = none at hu
      rw [Span.paired_last] at hu
      exact (show R s.lo ≠ none from by rw [show R s.lo = some _ from h.1.first]; simp) hu

omit h in
theorem selected (P : Placed n X) (i j : (P.tile L).Port) :
    P.primary L i j = 0 ∨ P.primary L i j = L (P.source L i) (P.target L j) := by
  cases P with
  | quiet s p => exact .inl rfl
  | move s d =>
    change Span.JoinedIdx s d at i j
    change directed (L.submatrix s.pos d.pos) i j = 0 ∨
      directed (L.submatrix s.pos d.pos) i j = L (s.paired d i) (s.column d j)
    cases i <;> cases j <;> simp [directed,Span.paired,Span.column]

end AH.Wick.Clock.Placed
