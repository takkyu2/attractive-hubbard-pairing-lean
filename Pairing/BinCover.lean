module

public import Pairing.MatchedWindow

/-! # Guard bands, short empty stretches and a cover of the long clock gaps -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group

variable {n : ℕ}

def future (h : ℕ) (i : Coord n) := (range (h+1)).image fun k : ℕ => i + k

theorem future_card (h : ℕ) (i : Coord n) : (future h i).card ≤ h+1 :=
  card_image_le.trans_eq (card_range _)

namespace Bin

variable (b : Bin n) (L : ℕ)

def strip (p d : ℕ) := (range d).image fun j => b.slot (p+j)

def guards := b.strip 0 (2*L) ∪ b.strip (b.len-3*L) (3*L)

def blocks := (range (b.len/L)).image fun i => b.strip (i*L) L

theorem strip_card {p d : ℕ} (hd : p+d ≤ b.len) : (b.strip p d).card = d := by
  rw [strip,card_image_of_injOn,card_range]
  intro i hi j hj he
  simp only [mem_coe,mem_range] at hi hj
  have hh := b.injective (by omega : p+i < b.len) (by omega : p+j < b.len) he
  omega

theorem strip_le (p d : ℕ) : (b.strip p d).card ≤ d :=
  card_image_le.trans_eq (card_range _)

theorem guards_le : (b.guards L).card ≤ 5*L :=
  (card_union_le ..).trans ((Nat.add_le_add (b.strip_le ..) (b.strip_le ..)).trans (by omega))

theorem blocks_le : (b.blocks L).card ≤ b.len/L := card_image_le.trans_eq (card_range _)

theorem full {T : Finset (Coord n)} (ht : T ∈ b.blocks L) : T ⊆ b.indices ∧ T.card = L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have h₀ : i*L + L ≤ b.len := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L (mem_range.mp hi : i+1 ≤ b.len/L)).trans (Nat.div_mul_le_self ..)
  refine ⟨?_,b.strip_card h₀⟩
  intro u hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  rw [mem_range] at hj
  exact b.slot_mem (by omega)

theorem middle {k : ℕ} (hk : k < b.len) (ha : b.slot k ∉ b.guards L) :
    2*L ≤ k ∧ k+3*L < b.len := by
  constructor
  · by_contra! he
    exact ha (mem_union_left _ (mem_image.mpr ⟨k,mem_range.mpr he,by simp⟩))
  by_contra! he
  exact ha (mem_union_right _ (mem_image.mpr
    ⟨k-(b.len-3*L),mem_range.mpr (by omega),congrArg b.slot (by omega)⟩))

theorem cover (hl : 0 < L) {k : ℕ} (hk : k+2*L ≤ b.len) :
    ∃ T ∈ b.blocks L, ∀ i ∈ T, ∃ j, k ≤ j ∧ j < k+2*L ∧ b.slot j = i := by
  let m := k/L+1
  have h₀ : k < m*L := by
    rw [show m = k/L+1 by rfl,Nat.succ_mul]
    have := Nat.mod_add_div k L
    rw [mul_comm L (k/L)] at this
    have := Nat.mod_lt k hl
    omega
  have h₁ : m*L ≤ k+L := by
    rw [show m = k/L+1 by rfl,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₂ : m+1 ≤ b.len/L := by rw [Nat.le_div_iff_mul_le hl,Nat.succ_mul]; omega
  refine ⟨_,mem_image.mpr ⟨m,mem_range.mpr h₂,rfl⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [mem_range] at hj
  exact ⟨m*L+j,by omega,by omega,rfl⟩

theorem near_slot {k l h : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ k+h) :
    b.slot l ∈ future h (b.slot k) := by
  refine mem_image.mpr ⟨l-k,mem_range.mpr (by omega),?_⟩
  rw [slot,slot,cut,cut,add_assoc,← Nat.cast_add,show k+1+(l-k)=l+1 by omega]

end Bin
end AH.Census.Group
