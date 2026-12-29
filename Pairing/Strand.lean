module

public import Pairing.MatchTiles

/-! # Occupied paths in a tiling are directed between successive occupied pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}
  {E : Finset σ} {l r : κ → σ}

namespace Placed

def lower : Placed n X → Span n X
  | .quiet a _ => a
  | .move _ b => b

def upper : Placed n X → Span n X
  | .quiet a _ => a
  | .move a _ => a

def enters (P : Placed n X) := P.lower.left
def leaves (P : Placed n X) := P.upper.right

def live : Placed n X → Bool
  | .quiet _ p => p
  | .move _ _ => true

theorem leg_lower (P : Placed n X) : P.leg P.lower := by
  cases P with
  | quiet => rfl
  | move => exact Or.inr rfl

theorem leg_upper (P : Placed n X) : P.leg P.upper := by
  cases P with
  | quiet => rfl
  | move => exact Or.inl rfl

theorem live_pins {P : Placed n X} (h : P.valid R) :
    R P.enters.1 = some (P.enters.2,P.live) ∧
    R P.leaves.1 = some (P.leaves.2,P.live) := by
  cases P with
  | quiet a p =>
    change a.BoundedBy R p p at h
    exact ⟨h.first,h.last⟩
  | move a b => exact ⟨h.2.1.first,h.1.last⟩

end Placed

namespace ArrayCore.Tiled

variable (g : Tiled R L A)
include g

theorem enters_inj : Function.Injective (fun i => (A i).enters) := by
  intro i j he
  have hu : (A i).lower.pos 0 = (A j).lower.pos 0 := by
    have h₁ : (A i).lower.lo = (A j).lower.lo := congrArg Prod.fst he
    have h₂ : (A i).lower.site = (A j).lower.site := congrArg Prod.snd he
    exact Prod.ext (Fin.ext (by simp [Span.pos,Span.time,h₁])) h₂
  obtain ⟨a,ha⟩ := ((A i).leg_iff L _).mpr ⟨_,(A i).leg_lower,0,hu⟩
  obtain ⟨b,hb⟩ := ((A j).leg_iff L _).mpr ⟨_,(A j).leg_lower,0,rfl⟩
  exact congrArg Sigma.fst (g.column_inj (a₁ := ⟨i,a⟩) (a₂ := ⟨j,b⟩) (ha.trans hb.symm))

theorem leaves_inj : Function.Injective (fun i => (A i).leaves) := by
  intro i j he
  have hi (i : σ) : ∃ k, (A i).target L k = (A i).leaves :=
    ((A i).leg_iff L _).mpr ⟨_,(A i).leg_upper,_,(A i).upper.pos_last⟩
  obtain ⟨a,ha⟩ := hi i
  obtain ⟨b,hb⟩ := hi j
  exact congrArg Sigma.fst (g.column_inj (a₁ := ⟨i,a⟩) (a₂ := ⟨j,b⟩) (ha.trans (he.trans hb.symm)))

end ArrayCore.Tiled

/-- `l` is the early terminal tile of each walk, `r` the late one.
E contains both terminal tiles and the intermediate tiles. -/
structure Strands (A : σ → Placed n X) (E : Finset σ) (l r : κ → σ) : Prop where
  live : ∀ i ∈ E, (A i).live = true
  early : ∀ j, l j ∈ E ∧ ∃ a, A (l j) = .quiet a true
  late : ∀ j, r j ∈ E ∧ ∃ a, A (r j) = .quiet a true
  start : Function.Injective l
  finish : Function.Injective r
  apart : ∀ j k, l j ≠ r k
  flow : ∀ z, (∃ i ∈ E, i ∉ Set.range r ∧ (A i).leaves = z) ↔
    ∃ i ∈ E, i ∉ Set.range l ∧ (A i).enters = z

namespace Strands

def marks (A : σ → Placed n X) (E : Finset σ) (r : κ → σ) (z : Grid n X) :=
  ∃ i ∈ E, i ∉ Set.range r ∧ (A i).leaves = z

def firstSpan (A : σ → Placed n X) (l : κ → σ) (j : κ) := (A (l j)).upper
def lastSpan (A : σ → Placed n X) (r : κ → σ) (j : κ) := (A (r j)).lower

variable (w : Strands A E l r) (g : Tiled R L A)
local notation "W" => marks A E r

include g

theorem exit_mark (i : σ) : W (A i).leaves ↔ i ∈ E ∧ i ∉ Set.range r := by
  constructor
  · rintro ⟨j,hj,hn,he⟩
    obtain rfl := g.leaves_inj he
    exact ⟨hj,hn⟩
  exact fun h => ⟨i,h.1,h.2,rfl⟩

include w

theorem entry_mark (i : σ) : W (A i).enters ↔ i ∈ E ∧ i ∉ Set.range l := by
  rw [marks,w.flow]
  constructor
  · rintro ⟨j,hj,hn,he⟩
    obtain rfl := g.enters_inj he
    exact ⟨hj,hn⟩
  exact fun h => ⟨i,h.1,h.2,rfl⟩

theorem true_mark {z : Grid n X} (h : W z) : R z.1 = some (z.2,true) := by
  obtain ⟨i,hi,_,rfl⟩ := h
  have hh := (Placed.live_pins (g.valid i)).2
  rw [w.live _ hi] at hh
  exact hh

theorem skip {z : Grid n X} (h : R z.1 = some (z.2,false)) : ¬ W z := by
  intro hm
  rw [w.true_mark g hm] at h
  simp at h

end Strands
end AH.Wick.Clock
