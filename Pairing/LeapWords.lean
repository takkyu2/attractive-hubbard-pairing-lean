module

public import Pairing.Tickets
public import Pairing.OrderedBin

/-! # A direction or a pause at each bin of each labelled walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I ι ρ B : Type} [AddCommGroup X] {δ : I → X}
  {D : B → Bin n} {x : ι → X}

abbrev Word (B I : Type) := B → Option (Dir I)
abbrev Scripts (ι B I : Type) := ι → Word B I
abbrev MarkSlot (s : Scripts ι B I) := {a : ι × B // s a.1 a.2 ≠ none}

def crew (s : Scripts ι B I) (a : MarkSlot s) := a.val.1
def slotOf (s : Scripts ι B I) (a : MarkSlot s) := a.val.2

def direction (δ : I → X) (v : Option (Dir I)) : X := v.elim 0 (AH.offset δ)

variable {s : Scripts ι B I} {p : ρ → ι × B}

theorem mark_slots (hp : Function.Injective p) (u : ρ → Dir I) :
    ∃ (s : Scripts ι B I) (a : ρ ≃ MarkSlot s), ∀ r,
      (a r).val = p r ∧ s (p r).1 (p r).2 = some (u r) := by
  let q (j : ι × B) := if h : j ∈ Set.range p then some (u h.choose) else none
  let s : Scripts ι B I := fun i b => q (i,b)
  have hq (r : ρ) : q (p r) = some (u r) := by
    have hh : p r ∈ Set.range p := ⟨r,rfl⟩
    rw [show q (p r) = _ from dite_eq_left hh,hp hh.choose_spec]
  let a : ρ → MarkSlot s := fun r => ⟨p r,by change q (p r) ≠ none; rw [hq]; simp⟩
  have hi : Function.Injective a := fun _ _ he => hp (congrArg Subtype.val he)
  have hs : Function.Surjective a := by
    intro j
    have hj : q j.val ≠ none := j.property
    by_cases h : j.val ∈ Set.range p
    · obtain ⟨r,he⟩ := h
      exact ⟨r,Subtype.ext he⟩
    exact (hj (dite_eq_right h)).elim
  exact ⟨s,Equiv.ofBijective a ⟨hi,hs⟩,fun r => ⟨rfl,hq r⟩⟩

variable [Fintype B]

def beforeBin (D : B → Bin n) (δ : I → X) (u : X) (s : Word B I) (b : B) :=
  u + ∑ a, if (D a).first < (D b).first then direction δ (s a) else 0

def afterAll (δ : I → X) (u : X) (s : Word B I) :=
  u + ∑ a, direction δ (s a)

variable {S : Finset (Coord n)} {L : ℕ}

theorem Ribbon.moments (d : Ribbon S D L) {b b' : B}
    {u : Fin (D b).len} {v : Fin (D b').len} (hn : b ≠ b') :
    (D b).stage u.val < (D b').stage v.val ↔ (D b).first < (D b').first := by
  have h₁ := d.where_in u.isLt
  have h₂ := d.where_in v.isLt
  constructor
  · intro h
    have := d.separate hn u.isLt v.isLt h
    omega
  intro h
  rcases lt_trichotomy ((D b).stage u.val) ((D b').stage v.val) with hh|hh|hh
  · exact hh
  · have hx := d.inside b h₁.1 h₁.2
    rw [hh] at hx
    exact (disjoint_left.mp (d.fill.1.dis _ _ hn) hx (d.inside b' h₂.1 h₂.2)).elim
  have := d.separate hn.symm v.isLt u.isLt hh
  omega

end AH.Census.Group
