module

public import Pairing.MatchTiles

/-! # Retaining a subset of moves, cutting occupied intervals and filling the remaining intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R R' : Pins n X} {L H : SqR (Grid n X)}
  {A : σ → Placed n X} {V : Finset σ} {s d : κ → Span n X}

/-- Every leg left after retaining the moves in V either becomes static or
is a terminal leg.  No matching conditions are required on the static legs. -/
structure Rewire (A : σ → Placed n X) (R' : Pins n X) (V : Finset σ)
    (s d : κ → Span n X) : Prop where
  kept : ∀ i ∈ V, ∃ a b, A i = .move a b ∧ (A i).valid R'
  from_full : ∀ i, (∃ j, A j = .quiet (s i) true) ∧ ∃ j, A j = .quiet (d i) true
  distinct₁ : Function.Injective s
  distinct₂ : Function.Injective d
  cuts : ∀ i, (s i).BoundedBy R' false true ∧ (d i).BoundedBy R' true false
  rest : ∀ i ∉ V, ∀ a, (A i).leg a →
    (∃ p, a.BoundedBy R' p p) ∨ ∃ j, a = s j ∨ a = d j

namespace Rewire

abbrev Static (A : σ → Placed n X) (R' : Pins n X) :=
  {z : Span n X × Bool // carried A z.1 ∧ z.1.BoundedBy R' z.2 z.2}

abbrev Part (A : σ → Placed n X) (R' : Pins n X) (V : Finset σ) (κ : Type) :=
  Static A R' ⊕ (↥V ⊕ κ)

def blocks (A : σ → Placed n X) (R' : Pins n X) (V : Finset σ)
    (s d : κ → Span n X) : Part A R' V κ → Placed n X
  | .inl a => .quiet a.val.1 a.val.2
  | .inr (.inl i) => A i.val
  | .inr (.inr i) => .move (s i) (d i)

def index (A : σ → Placed n X) (R' : Pins n X) (V : Finset σ)
    (i : κ) : Part A R' V κ := Sum.inr (.inr i)

theorem index_inj : Function.Injective (index (κ := κ) A R' V) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

variable (g : Rewire A R' V s d)
local notation "C" => blocks A R' V s d
include g

theorem valid (i : Part A R' V κ) : (C i).valid R' := by
  rcases i with a|i|i
  · exact a.property.2
  · obtain ⟨_,_,_,hi⟩ := g.kept _ i.property
    exact hi
  exact ⟨(g.cuts i).1,(g.cuts i).2,(g.cuts i).1.apart (g.cuts i).2⟩

theorem same (a : Span n X) : carried A a ↔ carried C a := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases hv : i ∈ V
    · exact ⟨.inr (.inl ⟨i,hv⟩),hi⟩
    rcases g.rest i hv a hi with ⟨p,hp⟩|⟨j,hj⟩
    · exact ⟨.inl ⟨(a,p),⟨i,hi⟩,hp⟩,rfl⟩
    exact ⟨.inr (.inr j),hj⟩
  rintro ⟨z,hz⟩
  rcases z with z|j|j
  · change a = z.val.1 at hz
    exact hz.symm ▸ z.property.1
  · exact ⟨j.val,hz⟩
  change a = s j ∨ a = d j at hz
  obtain ⟨⟨i,hi⟩,⟨k,hk⟩⟩ := g.from_full j
  rcases hz with rfl|rfl
  · exact ⟨i,by rw [hi]; rfl⟩
  exact ⟨k,by rw [hk]; rfl⟩

variable (h : Tiled R L A)
include h

theorem untouched {i : σ} {a b : Span n X} (hi : A i = .move a b) (j : κ) :
    ¬ (a = s j ∨ b = d j) := by
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := g.from_full j
  rintro (rfl|rfl)
  · have he : i = k := h.unique_leg (s := s j) (by rw [hi]; exact .inl rfl) (by rw [hk]; rfl)
    rw [he,hk] at hi
    contradiction
  have he : i = l := h.unique_leg (s := d j) (by rw [hi]; exact .inr rfl) (by rw [hl]; rfl)
  rw [he,hl] at hi
  contradiction

theorem pair_inj (i j : Part A R' V κ) (a b x y : Span n X)
    (hi : C i = .move a b) (hj : C j = .move x y) (he : a = x ∨ b = y) : i = j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp only [blocks] at hi hj <;> try contradiction
  · have e : i.val = j.val := by
      rcases he with rfl|rfl
      · exact h.unique_leg (s := a) (by rw [hi]; exact .inl rfl) (by rw [hj]; exact .inl rfl)
      exact h.unique_leg (s := b) (by rw [hi]; exact .inr rfl) (by rw [hj]; exact .inr rfl)
    rw [Subtype.ext e]
  · obtain ⟨rfl,rfl⟩ := Placed.move.inj hj
    exact (g.untouched h hi j he).elim
  · obtain ⟨rfl,rfl⟩ := Placed.move.inj hi
    exact (g.untouched h hj i (he.imp Eq.symm Eq.symm)).elim
  obtain ⟨rfl,rfl⟩ := Placed.move.inj hi
  obtain ⟨rfl,rfl⟩ := Placed.move.inj hj
  have e : i = j := he.elim (fun e => g.distinct₁ e) (fun e => g.distinct₂ e)
  rw [e]

theorem inj : Function.Injective C := by
  intro i j he
  cases e : C i with
  | quiet a p =>
    have aux (z : Part A R' V κ) (hz : C z = .quiet a p) :
        ∃ x, z = .inl x ∧ x.val = (a,p) := by
      rcases z with z|z|z
      · obtain ⟨h₁,h₂⟩ := Placed.quiet.inj hz
        exact ⟨z,rfl,Prod.ext h₁ h₂⟩
      · obtain ⟨x,y,hz',_⟩ := g.kept _ z.property
        simp only [blocks,hz'] at hz
        contradiction
      simp [blocks] at hz
    obtain ⟨u,rfl,hu⟩ := aux i e
    obtain ⟨v,rfl,hv⟩ := aux j (he.symm.trans e)
    exact congrArg Sum.inl (Subtype.ext (hu.trans hv.symm))
  | move a b => exact g.pair_inj h _ _ _ _ _ _ e (he.symm.trans e) (.inl rfl)

theorem tiled : Tiled R' H C := tiled_of_pairs g.valid (g.inj h) (g.pair_inj h)

end Rewire
end AH.Wick.Clock
