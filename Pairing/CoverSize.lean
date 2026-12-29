module

public import Pairing.Activity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cover the visible unmatched sites by the fewest lattice bonds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Wire

variable {X I J : Type} [Fintype J] [AddCommGroup X] (e : J ↪ X) (δ : I → X)
  {z w : Fock J} {s : Bool} {a : Arc X I}

def touches (x : X) (a : Arc X I) := x = dst δ a ∨ x = src δ a

theorem touch_rate {x : X} (h : touches δ x a) : 1 ≤ incidence δ x a := by
  rcases h with rfl|rfl <;> simp only [incidence,ite_true] <;> split_ifs <;> norm_num

def shields (z : Fock J) (C : Finset (Arc X I)) :=
  ∀ j ∈ odd z, ∃ a ∈ C, touches δ (e j) a

variable [Nonempty I]

theorem shield_exists (z : Fock J) :
    ∃ n : ℕ, ∃ C : Finset (Arc X I), C.card = n ∧ shields e δ z C := by
  let f := fun j => ((e j,Classical.arbitrary I),false)
  exact ⟨_,(odd z).image f,rfl,fun j hj =>
    ⟨f j,mem_image_of_mem _ hj,Or.inr rfl⟩⟩

def cover (z : Fock J) := Nat.find (shield_exists e δ z)

theorem attain (z : Fock J) : ∃ C, C.card = cover e δ z ∧ shields e δ z C :=
  Nat.find_spec (shield_exists e δ z)

theorem minimal {C : Finset (Arc X I)} (h : shields e δ z C) :
    cover e δ z ≤ C.card :=
  Nat.find_min' (shield_exists e δ z) ⟨C,rfl,h⟩

omit [Nonempty I] in
theorem stays {j : J} (h : agrees e z w s (dst δ a) (src δ a))
    (hn : ¬ touches δ (e j) a) : j ∈ odd z ↔ j ∈ odd w := by
  have hd : dst δ a ≠ e j := fun h => hn (Or.inl h.symm)
  have ht : src δ a ≠ e j := fun h => hn (Or.inr h.symm)
  have hp (v : Fock J) : j ∈ odd v ↔ diffAt v j ≠ 0 := by
    simp only [odd,diffAt,mem_filter,mem_univ,true_and,bit]
    rcases Bool.eq_false_or_eq_true (v.1 j) with h₁|h₁ <;>
      rcases Bool.eq_false_or_eq_true (v.2 j) with h₂|h₂ <;> simp [h₁,h₂]
  rw [hp,hp,sub_eq_zero.mp (show diffAt z j - diffAt w j = 0 from by
    simpa [pin,hd,ht] using (h j).2)]

theorem drop_le_one (h : agrees e z w s (dst δ a) (src δ a)) :
    cover e δ z ≤ cover e δ w + 1 := by
  obtain ⟨C,hc,hs⟩ := attain e δ w
  rw [← hc]
  apply le_trans _ (card_insert_le a C)
  apply minimal
  intro j hj
  by_cases hh : touches δ (e j) a
  · exact ⟨a,mem_insert_self ..,hh⟩
  obtain ⟨b,hb,he⟩ := hs j ((stays e δ h hh).mp hj)
  exact ⟨b,mem_insert_of_mem hb,he⟩

end AH.Census
