module

public import Pairing.ParkQueue
import Mathlib.Tactic.Linarith

/-! # Recombination of disjoint patches by exhaustion of the available mass -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {w w' : Bond n → ℕ}

theorem patch_small (w : Bond n → ℕ) : (patch w).card ≤ ∑ e, w e :=
  (capacity (queue w)).trans_eq (length w)

theorem patch_exact (h : patch w ≠ univ) : (patch w).card = ∑ e, w e :=
  (capacity_eq h).trans (length w)

@[simp] theorem patch_zero : patch (0 : Bond n → ℕ) = ∅ :=
  Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using patch_small (0 : Bond n → ℕ)))

theorem patch_join (hd : Disjoint (patch w) (patch w')) :
    patch (w+w') = patch w ∪ patch w' := by
  have hs : patch w ∪ patch w' ⊆ patch (w+w') :=
    union_subset (patch_mono fun e => Nat.le_add_right _ _) (patch_mono fun e => Nat.le_add_left _ _)
  by_cases h₁ : patch w = univ
  · rw [show patch w ∪ patch w' = univ by ext; simp [h₁]] at hs ⊢
    exact Subset.antisymm (subset_univ _) hs
  by_cases h₂ : patch w' = univ
  · rw [show patch w ∪ patch w' = univ by ext; simp [h₂]] at hs ⊢
    exact Subset.antisymm (subset_univ _) hs
  refine (eq_of_subset_of_card_le hs ?_).symm
  rw [card_union_of_disjoint hd,patch_exact h₁,patch_exact h₂,← sum_add_distrib]
  exact patch_small (w+w')

theorem patch_total {I : Type} (J : Finset I) (w : I → Bond n → ℕ)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (patch (w i)) (patch (w j))) :
    patch (∑ i ∈ J, w i) = J.biUnion (fun i => patch (w i)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have hs : J ⊆ insert i J := subset_insert ..
    have he := ih (fun j hj k hk => hd j (hs hj) k (hs hk))
    rw [sum_insert hi,patch_join,biUnion_insert,he]
    rw [he]
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨j,hj,hz'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hd i (mem_insert_self ..) j (hs hj)
      (fun h' => hi (h'.symm ▸ hj))) hz hz'

end AH.Park
