module

public import Pairing.SelectPins

/-! # Stabilization and comparison of successive deletion tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X : Type} [Fintype X] {P Q : Finset X → X → Prop} {x : X}

def sieveStage (P : Finset X → X → Prop) : ℕ → Finset X
  | 0 => univ
  | k+1 => (sieveStage P k).filter (P (sieveStage P k))

def settled (P : Finset X → X → Prop) := sieveStage P (Fintype.card X)

local notation "𝑆" => sieveStage P
local notation "𝑊" => settled P

theorem sieveStage.step (P : Finset X → X → Prop) (k : ℕ) :
    sieveStage P (k+1) ⊆ sieveStage P k := by
  rw [sieveStage]
  exact filter_subset _ _

theorem sieveStage.decreasing : Antitone 𝑆 := antitone_nat_of_succ_le (sieveStage.step P)

theorem settled.stays : 𝑆 (Fintype.card X+1) = 𝑊 := by
  have aux (k : ℕ) : 𝑆 (k+1) = 𝑆 k ∨ (𝑆 k).card + k ≤ Fintype.card X := by
    induction k with
    | zero => exact Or.inr (by simp [sieveStage])
    | succ k ih =>
      rcases ih with he|he
      · exact Or.inl (by rw [sieveStage,he]; exact he)
      by_cases hx : 𝑆 (k+1) = 𝑆 k
      · exact Or.inl (by rw [sieveStage,hx]; exact hx)
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sieveStage.step P k,hx⟩)
      right
      omega
  rcases aux (Fintype.card X) with h|h
  · exact h
  have hl : (𝑆 (Fintype.card X)).card = 0 := by omega
  apply Subset.antisymm (sieveStage.step _ _)
  rw [card_eq_zero.mp hl]
  exact empty_subset _

theorem settled.local_test (hx : x ∈ 𝑊) : P 𝑊 x := by
  have h := hx
  rw [← settled.stays,sieveStage] at h
  exact (mem_filter.mp h).2

theorem settled.retains (hx : ∀ G, P G x) : x ∈ 𝑊 := by
  suffices ∀ k, x ∈ 𝑆 k from this _
  intro k
  induction k with
  | zero => exact mem_univ _
  | succ k ih => rw [sieveStage]; exact mem_filter.mpr ⟨ih,hx _⟩

theorem settled.same (hh : ∀ G, 𝑊 ⊆ G → P G = Q G) : 𝑊 = settled Q := by
  have aux (k : ℕ) (hk : k ≤ Fintype.card X) : 𝑆 k = sieveStage Q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      simp only [sieveStage]
      rw [hh _ (sieveStage.decreasing hk'),ih hk']
  exact aux _ le_rfl

end AH.Census.Group.Heat.Motion.Passage
