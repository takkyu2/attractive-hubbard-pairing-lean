module

public import Pairing.SimultaneousActivity
import Mathlib.Tactic.Linarith

/-! # A time bin with at most three changes admits a single-hop readout -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Wire

variable {X J C I : Type} {n : ℕ} (F : J → C) (c : C)
  {u v : Fock J} {e : J ↪ X} {x y : X} {s : Bool}

def layer (s : Bool) (u : Fock J) : Bits J := if s then u.2 else u.1

def same (s : Bool) (u v : Fock J) : Prop :=
  ∀ j, F j = c → layer s u j = layer s v j

theorem layer_accepts {j : J} {b : Bool} (h : accepts u (j,b)) (s : Bool) :
    layer s u j = b := by
  cases s
  · exact h.1
  exact h.2

theorem bit_eq {b d : Bool} (h : bit b = bit d) : b = d := by
  cases b <;> cases d <;> simp_all [bit]

theorem selected (h : agrees e u v s x y) (j : J) :
    bit (layer s u j) - bit (layer s v j) = pin (e j) x - pin (e j) y ∧
    layer (!s) u j = layer (!s) v j := by
  obtain ⟨h₁,h₂⟩ := h j
  cases s <;> simp only [sign,totalAt,diffAt,Bool.false_eq_true,ite_true,ite_false,layer,
    Bool.not_false,Bool.not_true] at * <;>
    exact ⟨by linarith only [h₁,h₂],bit_eq (by linarith only [h₁,h₂])⟩

theorem inactive (h : agrees e u v s x y) : same F c (!s) u v :=
  fun j _ => (selected h j).2

theorem resting (h : agrees e u v s x y) (he : equal F c u v) (b : Bool) : same F c b u v := by
  intro j hj
  have hh := (h j).2
  rw [he j hj,sub_self,eq_comm] at hh
  have hp := (mul_eq_zero.mp hh).resolve_left (by cases s <;> simp [sign])
  have hd := (h j).1.trans hp
  have hf := he j hj
  unfold diffAt at hf
  unfold totalAt at hd
  cases b <;> apply bit_eq <;> simp only [layer,Bool.false_eq_true,ite_true,ite_false] <;>
    linarith only [hd,hf]

variable [AddCommGroup X] {δ : I → X} {S D : Finset (Coord n)} {z : State J n} {R : Tape n J}

def jumps (D : Finset (Coord n)) (z : State J n) (s : Bool) :=
  D.filter fun i => ¬same F c s (z (i-1)) (z i)

theorem counted (h : legal e δ S z R) (hd : D ⊆ S) (s : Bool) :
    jumps F c D z s ⊆ changes F c S z ∩ D := by
  intro i hi
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hd hi,?_⟩,hi⟩
  intro he
  apply hx
  rcases (h i (hd hi)).1 with hu|⟨b,a,hu⟩
  · rw [hu]; exact fun _ _ => rfl
  exact resting F c hu he s

theorem one_layer (h : legal e δ S z R) (hd : D ⊆ S) :
    Disjoint (jumps F c D z false) (jumps F c D z true) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  rcases (h i (hd hi)).1 with hu|⟨b,a,hu⟩
  · apply hx; rw [hu]; exact fun _ _ => rfl
  have he := inactive F c hu
  cases b
  · exact (mem_filter.mp hj).2 he
  exact hx he

theorem sparse_spin (h : legal e δ S z R) (hd : D ⊆ S)
    (hc : (changes F c S z ∩ D).card < 4) :
    ∃ s, (jumps F c D z s).card ≤ 1 := by
  have h₀ := card_le_card (union_subset (counted F c h hd false) (counted F c h hd true))
  rw [card_union_of_disjoint (one_layer F c h hd)] at h₀
  by_cases hh : (jumps F c D z false).card ≤ 1
  · exact ⟨false,hh⟩
  exact ⟨true,by omega⟩

theorem arc_of_jump (h : legal e δ S z R) (hd : D ⊆ S) {i : Coord n}
    (hi : i ∈ jumps F c D z s) :
    ∃ a : Arc X I, ∀ j, bit (layer s (z (i-1)) j) - bit (layer s (z i) j) =
      pin (e j) (dst δ a) - pin (e j) (src δ a) := by
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  rcases (h i (hd hi)).1 with hu|⟨b,a,hu⟩
  · exact (hx (by rw [hu]; exact fun _ _ => rfl)).elim
  have he : s = b := by
    by_contra hn
    exact hx (by rw [show s = !b by cases s <;> cases b <;> simp_all]; exact inactive F c hu)
  exact ⟨a,fun j => by rw [he]; exact (selected hu j).1⟩

end AH.Census.Group
