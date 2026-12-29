module

public import Pairing.RegularReadout

/-! # The same occupation on either side of a cut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C X I B : Type} [Fintype B] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} (F : J → C) (c : C) (D : B → Bin n) (R : Tape n J)

def coherent (L : ℕ) := ∃ w : Coord n → Bits J, ∀ b j, F j = c →
  ∀ l p, (D b).marks R j l p →
    (l < 2*L → p = w ((D b).cut 0) j) ∧
    ((D b).len ≤ l+2*L → p = w ((D b).cut (D b).len) j)

variable {D R} {S : Finset (Coord n)} {z : State J n} {L : ℕ} {a r : ℝ}

theorem seam [Fintype J] (hd : Layout S D) (hl : legal e δ S z R)
    (hn : ¬spoiled F c D S z L a r) : coherent F c D R L := by
  refine ⟨fun i => layer false (z i),?_⟩
  intro b j hj l p hm
  have hp := (D b).reads z false hl (hd.sub b) hm
  have hu {i} (hi : i < (D b).len)
      (hj' : (D b).slot i ∈ jumps F c (D b).indices z false) :
      2*L ≤ i ∧ i+3*L < (D b).len := by
    have hc := (mem_inter.mp (counted F c hl (hd.sub b) false hj')).1
    exact (D b).middle L hi fun hg => hn (.inr (.inr
      (.inl ⟨_,hc,.inr (mem_biUnion.mpr ⟨b,mem_univ _,hg⟩)⟩)))
  constructor
  · intro hh
    refine hp.1.symm.trans ((D b).constant_between F c z false
      (Nat.zero_le l) hm.1.le ?_ hj).symm
    intro i _ hi hx
    have := hu (hi.trans hm.1) hx
    omega
  intro hh
  refine hp.2.symm.trans ((D b).constant_between F c z false hm.1 le_rfl ?_ hj)
  intro i hi hi' hx
  have := hu hi' hx
  omega

omit [Fintype B] in
theorem coherent.same {F : J → C} {c : C} (hw : coherent F c D R L)
    {b b' : B} (h : (D b).cut (D b).len = (D b').cut 0)
    {j : J} (hj : F j = c) {l l' : ℕ} {p p' : Bool}
    (hl : (D b).marks R j l p) (hl' : (D b').marks R j l' p')
    (h₁ : (D b).len ≤ l+2*L) (h₂ : l' < 2*L) : p = p' := by
  obtain ⟨w,hw⟩ := hw
  rw [(hw b j hj l p hl).2 h₁,(hw b' j hj l' p' hl').1 h₂,h]

end AH.Census.Group
