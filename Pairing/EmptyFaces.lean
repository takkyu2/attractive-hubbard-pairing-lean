module

public import Pairing.EmptySeries

/-! # Both strings of idle rows cost vanishing weight, uniformly in their positions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Records Panel Wire


open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n N k : ℕ}
  {a b : Fin (side n)} {ε : ℝ}
local notation "Ω" => Record X (side n)
local notation "W" => original δ t U μ β i

open Census.Group

def faceRows {N : ℕ} (k : ℕ) (a : Fin N) :=
  univ.filter fun j => a ≤ j ∧ j.val ≤ a.val + 2*k

theorem faceRows_size (k : ℕ) (a : Fin N) :
    (faceRows k a).card ≤ 2*k+1 := by
  have he : (faceRows k a).card ≤ (Icc a.val (a.val + 2*k)).card :=
    card_le_card_of_injOn Fin.val (fun _ hj => mem_Icc.mpr (mem_filter.mp hj).2)
      Fin.val_injective.injOn
  rw [Nat.card_Icc] at he
  omega

def clearRows (k : ℕ) (a b z : Fin N) (T : Record X N) :=
  T z = none ∧ idleRows k a T ∧ idleRows k b T

variable {U β}

theorem free_rows (k : ℕ) (hU : 0 < U) (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, N = side n →
      ∀ (a b z : Fin (side n)) (E : Finset (Record X (side n))),
        (∀ T ∈ E, ¬ clearRows k a b z T) → ∑ T ∈ E, W T ≤ ε := by
  filter_upwards [idle_tail δ t μ i (2*k+1+(2*k+1)+1) hU hβ hε]
    with N hp n hN a b z E he
  apply hp n hN (insert z (faceRows k a ∪ faceRows k b)) E
  · exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add (faceRows_size ..) (faceRows_size ..))) _)
  intro T hT
  by_contra! hn
  exact he _ hT ⟨hn z (mem_insert_self ..),
    fun j h h' => hn j (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,h'⟩))),
    fun j h h' => hn j (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,h'⟩)))⟩

end AH.Sweep
