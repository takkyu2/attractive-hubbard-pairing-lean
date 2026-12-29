module

public import Pairing.TileCover

/-! # Two bounded intervals with a common physical column coincide -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X : Type} {n : ℕ}

instance [Fintype X] : Fintype (Span n X) := Fintype.ofInjective
  (fun s : Span n X => (s.site,s.lo,s.hi))
  (by rintro ⟨x,l,r,h⟩ ⟨y,i,j,k⟩ he; simp at he; obtain ⟨rfl,rfl,rfl⟩ := he; rfl)

def Placed.code : Placed n X → (Span n X × Bool) ⊕ (Span n X × Span n X)
  | .quiet s p => .inl (s,p)
  | .move s d => .inr (s,d)

instance [Fintype X] : Fintype (Placed n X) := Fintype.ofInjective Placed.code (by
  rintro (⟨s,p⟩|⟨s,d⟩) (⟨t,q⟩|⟨t,a⟩) he <;> simp_all [Placed.code])

instance [Fintype X] : LinearOrder (Placed n X) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

variable {R : Pins n X} {s d : Span n X} {p q p' q' : Bool}

theorem Span.BoundedBy.collision (h : s.BoundedBy R p q) (g : d.BoundedBy R p' q')
    {i : s.Idx} {j : d.Idx} (he : s.pos i = d.pos j) :
    s = d ∧ p = p' ∧ q = q' := by
  have hx : s.site = d.site := congrArg Prod.snd he
  have ht : s.time i = d.time j := congrArg Prod.fst he
  have ha := s.loc i
  have hb := d.loc j
  have hl : s.lo = d.lo := by
    rcases lt_trichotomy s.lo d.lo with hv|hv|hv
    · exact (h.middle _ hv (by omega) p' (hx.symm ▸ g.first)).elim
    · exact hv
    exact (g.middle _ hv (by omega) p (hx ▸ h.first)).elim
  have hr : s.hi = d.hi := by
    rcases lt_trichotomy s.hi d.hi with hv|hv|hv
    · exact (g.middle _ (by omega) hv q (hx ▸ h.last)).elim
    · exact hv
    exact (h.middle _ (by omega) hv q' (hx.symm ▸ g.last)).elim
  have hd : s = d := by
    cases s; cases d; simp only at hx hl hr; congr
  subst d
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj ((show R s.lo = some _ from h.first).symm.trans g.first))).2,
    (Prod.mk.inj (Option.some.inj ((show R s.hi = some _ from h.last).symm.trans g.last))).2⟩

theorem Placed.collision {P Q : Placed n X} {L : SqR (Grid n X)}
    (h : P.valid R) (g : Q.valid R) {i : (P.tile L).Port} {j : (Q.tile L).Port}
    (he : P.target L i = Q.target L j) :
    P = Q ∨ ∃ s d s' d', P = .move s d ∧ Q = .move s' d' ∧ (s = s' ∨ d = d') := by
  cases P with
  | quiet s p =>
    change s.BoundedBy R p p at h
    cases Q with
    | quiet d q =>
      have gg : d.BoundedBy R q q := g
      obtain ⟨hs,hq,_⟩ := h.collision gg (i := i) (j := j) he
      exact .inl (by rw [hs,hq])
    | move t a =>
      change Span.JoinedIdx t a at j
      cases j with
      | inl j => obtain ⟨_,rfl,hp⟩ := h.collision g.1 (j := j) he; contradiction
      | inr j => obtain ⟨_,rfl,hp⟩ := h.collision g.2.1 (j := j) he; contradiction
  | move s d =>
    change Span.JoinedIdx s d at i
    cases Q with
    | quiet t p =>
      change t.BoundedBy R p p at g
      cases i with
      | inl i => obtain ⟨_,rfl,hp⟩ := g.collision h.1 (j := i) he.symm; contradiction
      | inr i => obtain ⟨_,rfl,hp⟩ := g.collision h.2.1 (j := i) he.symm; contradiction
    | move t a =>
      refine .inr ⟨s,d,t,a,rfl,rfl,?_⟩
      change Span.JoinedIdx t a at j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact .inl (h.1.collision g.1 (i := i) (j := j) he).1
        | inr j => exact (Bool.false_ne_true (h.1.collision g.2.1 (i := i) (j := j) he).2.1).elim
      | inr i =>
        cases j with
        | inl j => exact (Bool.false_ne_true (h.2.1.collision g.1 (i := i) (j := j) he).2.1.symm).elim
        | inr j => exact .inr (h.2.1.collision g.2.1 (i := i) (j := j) he).1

end AH.Wick.Clock
