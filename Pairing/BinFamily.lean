module

public import Pairing.ClockRoom

/-! # A family of disjoint bins in a time window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C X I B : Type} [Fintype B] (S : Finset (Coord n)) (D : B → Bin n)

structure Layout : Prop where
  sub : ∀ b, (D b).indices ⊆ S
  dis : ∀ b b', b ≠ b' → Disjoint (D b).indices (D b').indices

def allGuards (L : ℕ) := univ.biUnion fun b => (D b).guards L
def allBlocks (L : ℕ) := univ.biUnion fun b => (D b).blocks L

theorem guards_card (L : ℕ) : (allGuards D L).card ≤ Fintype.card B * (5*L) := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun b _ => (D b).guards_le L)

variable {S D} (hd : Layout S D)
include hd

theorem Layout.blocks (L : ℕ) : ∀ t ∈ allBlocks D L, t ⊆ S ∧ L ≤ t.card := by
  intro t ht
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ht
  obtain ⟨hs,he⟩ := (D b).full L hb
  exact ⟨hs.trans (hd.sub b),he.ge⟩

omit [Fintype B] in
theorem Layout.length (T : Finset B) : ∑ b ∈ T, (D b).len ≤ S.card := by
  simp_rw [← Bin.size]
  rw [← card_biUnion (fun i _ j _ hij => hd.dis i j hij)]
  exact card_le_card (biUnion_subset.mpr fun b _ => hd.sub b)

theorem Layout.block_count (L : ℕ) : (allBlocks D L).card * L ≤ S.card := by
  apply (Nat.mul_le_mul_right L card_biUnion_le).trans
  rw [sum_mul]
  refine le_trans ?_ (hd.length univ)
  exact sum_le_sum fun b _ =>
    (Nat.mul_le_mul_right L ((D b).blocks_le L)).trans (Nat.div_mul_le_self ..)

variable [AddCommGroup X] (F : J → C) (c : C) {e : J ↪ X} {δ : I → X} {R : Tape n J}
  {z : State J n}

omit hd in
def moving (D : B → Bin n) (R : Tape n J) :=
  univ.filter fun b => ¬stays F c (D b) R

theorem Layout.n_moving (hl : legal e δ S z R) :
    (moving F c D R).card ≤ (changes F c S z).card := by
  let T := moving F c D R
  let J₀ := fun b => jumps F c (D b).indices z false
  have h₁ (b) (hb : b ∈ T) : 1 ≤ (J₀ b).card := by
    have hh : J₀ b ≠ ∅ := fun he => (mem_filter.mp hb).2
      (static_read F c _ hl (hd.sub b) he)
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr hh)
  have h₂ : (T : Set B).PairwiseDisjoint J₀ := by
    intro b _ a _ hne
    exact (hd.dis b a hne).mono (filter_subset ..) (filter_subset ..)
  have h₃ : T.biUnion J₀ ⊆ changes F c S z :=
    biUnion_subset.mpr fun b _ => (counted F c hl (hd.sub b) _).trans inter_subset_left
  have hh := sum_le_sum h₁
  rw [← card_biUnion h₂,sum_const,smul_eq_mul,mul_one] at hh
  exact hh.trans (card_le_card h₃)

end AH.Census.Group
