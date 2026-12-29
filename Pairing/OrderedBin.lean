module

public import Pairing.ClassicalClock

/-! # Consecutive straight bins and their common cut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}


structure Ribbon (S : Finset (Coord n)) (D : B → Bin n) (L : ℕ) : Prop where
  fill : fills S D
  straight : ∀ i, Straight (D i)
  convex : ∀ a b v : Fin (side n), Wire.zIndex n a ∈ S → Wire.zIndex n b ∈ S →
    a < v → v < b → Wire.zIndex n v ∈ S
  long : ∀ i, 2*L ≤ (D i).len
  pos : 0 < L

def Bin.first (b : Bin n) := (b.stage 0).val
def Bin.stop (b : Bin n) := b.first + b.len

theorem Bin.slot_val (b : Bin n) (l : ℕ) : b.slot l = ((b.stage l).val : Coord n) :=
  ((Wire.zIndex n).apply_symm_apply (b.slot l)).symm

theorem Bin.next {b b' : Bin n} (hb : Straight b) (hl : 0 < b.len)
    (he : b.stop = b'.first) : b.cut b.len = b'.cut 0 := by
  have hh : b.cut b.len = b.slot (b.len - 1) := by
    rw [Bin.slot,Nat.sub_add_cancel hl]
  rw [hh,← b'.pred 0,Bin.slot_val,Bin.slot_val,hb _ (by omega)]
  have he' : (b'.stage 0).val = ((b.stage 0).val + (b.len - 1)) + 1 := by
    unfold Bin.stop Bin.first at he
    omega
  simp only [he',Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

namespace Ribbon
variable (a : Ribbon S D L)
include a

theorem member (hv : Wire.zIndex n v ∈ S) : ∃ i l, l < (D i).len ∧ (D i).stage l = v := by
  rw [← a.fill.2] at hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  obtain ⟨l,hl,he⟩ := mem_image.mp hi
  exact ⟨i,l,mem_range.mp hl,by rw [Bin.stage,he,Equiv.symm_apply_apply]⟩

theorem sub (hl : l < (D i).len) : Wire.zIndex n ((D i).stage l) ∈ S := by
  rw [Bin.stage,Equiv.apply_symm_apply]
  exact a.fill.1.sub i ((D i).slot_mem hl)

theorem where_in (hl : l < (D i).len) :
    (D i).first ≤ ((D i).stage l).val ∧ ((D i).stage l).val < (D i).stop := by
  rw [a.straight _ _ hl,Bin.stop,Bin.first]; omega

theorem inside (i : B) (h₁ : (D i).first ≤ v.val) (h₂ : v.val < (D i).stop) :
    Wire.zIndex n v ∈ (D i).indices := by
  unfold Bin.stop at h₂
  let l := v.val - (D i).first
  have hl : l < (D i).len := by unfold l; omega
  have hh : (D i).stage l = v := by
    apply Fin.ext
    rw [a.straight _ _ hl]
    unfold l Bin.first at *
    omega
  rw [← hh,Bin.stage,Equiv.apply_symm_apply]
  exact (D i).slot_mem hl

theorem separate (hne : i ≠ k) (hl : l < (D i).len) (hr : r < (D k).len)
    (hv : (D i).stage l < (D k).stage r) :
    (D i).stop ≤ (D k).first := by
  have h₁ := a.where_in hl
  have h₂ := a.where_in hr
  have h₃ : 0 < (D k).len := by omega
  have h₄ := a.where_in h₃
  have h₅ : ((D k).stage 0).val = (D k).first := rfl
  by_contra! he
  have hd := disjoint_left.mp (a.fill.1.dis i k hne)
  by_cases ht : (D i).first ≤ (D k).first
  · exact hd (a.inside i (v := (D k).stage 0) ht he) (a.inside k h₄.1 h₄.2)
  exact hd (a.inside i h₁.1 h₁.2) (a.inside k (by omega) (by omega))

end Ribbon
end AH.Census.Group
