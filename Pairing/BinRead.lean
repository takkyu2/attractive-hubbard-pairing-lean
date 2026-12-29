module

public import Pairing.TimeBin

/-! # Removing the unobserved spin labels inside a bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Wire

variable {n : ℕ} {J X C I : Type} [AddCommGroup X] (e : J ↪ X) (δ : I → X)
  (F : J → C) (c : C) (b : Bin n) (R : Tape n J)

def stays := ∃ u : Bits J, ∀ j, F j = c → ∀ k v, b.marks R j k v → v = u j

structure Passage (k : ℕ) (a : Arc X I) (u v : Bits J) : Prop where
  mem : k < b.len
  empty : R (b.slot k) = none
  shift : ∀ j, F j = c → bit (u j) - bit (v j) =
    pin (e j) (dst δ a) - pin (e j) (src δ a)
  alters : ∃ j, F j = c ∧ u j ≠ v j
  follow : ∀ j, F j = c → ∀ l p, b.marks R j l p → p = if l < k then u j else v j

def readable (W : Coord n → Prop) := stays F c b R ∨
  ∃ k a u v, W (b.slot k) ∧ Passage e δ F c b R k a u v

variable {e δ R} {z : State J n} {S : Finset (Coord n)} {s : Bool}
  (h : legal e δ S z R) (hs : b.indices ⊆ S)
include h hs

theorem static_read (he : jumps F c b.indices z s = ∅) : stays F c b R := by
  refine ⟨b.line z s 0,fun j hj k p hm => ?_⟩
  have h₀ := b.constant_between F c z s (Nat.zero_le k) hm.1.le
    (fun _ _ _ => by simp [he]) hj
  exact ((b.reads z s h hs hm).1.symm.trans h₀.symm)

theorem moving_read {k : ℕ} (hk : k < b.len) (he : jumps F c b.indices z s = {b.slot k}) :
    ∃ a u v, Passage e δ F c b R k a u v := by
  have h₀ : b.slot k ∈ jumps F c b.indices z s := he ▸ mem_singleton_self _
  obtain ⟨a,ha⟩ := arc_of_jump F c h hs h₀
  refine ⟨a,b.line z s k,b.line z s (k+1),hk,b.no_read F c z s h hs h₀,?_,?_,?_⟩
  · intro j _
    rw [b.pred] at ha
    exact ha j
  · by_contra! h'
    apply (mem_filter.mp h₀).2
    rw [b.pred]
    exact h'
  intro j hj l p hm
  have h₁ := (b.reads z s h hs hm).2.symm
  have h₂ {i} (hi : i < b.len) (h' : i ≠ k) : b.slot i ∉ jumps F c b.indices z s := by
    rw [he,mem_singleton]
    exact fun hn => h' (b.injective hi hk hn)
  split
  · rename_i hl
    exact h₁.trans (b.constant_between F c z s (Nat.succ_le_of_lt hl) hk.le
      (fun i _ hi => h₂ (hi.trans hk) hi.ne) hj)
  rename_i hl
  exact h₁.trans (b.constant_between F c z s (by omega : k+1 ≤ l+1) hm.1
    (fun i hi h' => h₂ (h'.trans_le hm.1) (by omega)) hj).symm

theorem decode {W : Coord n → Prop} (hc : (changes F c S z ∩ b.indices).card < 4)
    (hw : ∀ i ∈ changes F c S z ∩ b.indices, W i) :
    readable e δ F c b R W := by
  obtain ⟨s,hh⟩ := sparse_spin F c h hs hc
  rcases (jumps F c b.indices z s).eq_empty_or_nonempty with he|he
  · exact Or.inl (static_read F c b h hs he)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (jumps F c b.indices z s).card = 1 by
    have := card_pos.mpr he; omega)
  have hh := counted F c h hs s
  rw [hi,singleton_subset_iff] at hh
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_inter.mp hh).2
  obtain ⟨a,u,v,hp⟩ := moving_read F c b h hs (mem_range.mp hk) hi
  exact Or.inr ⟨k,a,u,v,hw _ hh,hp⟩

end AH.Census.Group
