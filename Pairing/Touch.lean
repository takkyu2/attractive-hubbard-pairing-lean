module

public import Pairing.CoverSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jumps outside the one-step neighbourhood create a new unmatched component -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Wire

variable {X I J : Type} [Fintype J] [AddCommGroup X] (e : J ↪ X) (δ : I → X)
  {z w : Fock J} {s : Bool} {a : Arc X I}

def adjacent (z : Fock J) (a : Arc X I) :=
  ∃ j ∈ odd z, ∃ b, touches δ (e j) b ∧ (touches δ (dst δ b) a ∨ touches δ (src δ b) a)

theorem away (hn : ¬ adjacent e δ z a) {j : J} (hj : j ∈ odd z) : ¬touches δ (e j) a :=
  fun h => hn ⟨j,hj,a,h,Or.inl (Or.inl rfl)⟩

theorem created (h : agrees e z w s (dst δ a) (src δ a)) (hne : z ≠ w)
    (hn : ¬ adjacent e δ z a) : ∃ j ∈ odd w, touches δ (e j) a := by
  obtain ⟨j,hj⟩ := must_change e h hne
  have ha : touches δ (e j) a := by
    by_contra hh
    exact hj (by simp [pin,show dst δ a ≠ e j from fun h => hh (Or.inl h.symm),
      show src δ a ≠ e j from fun h => hh (Or.inr h.symm)])
  refine ⟨j,?_,ha⟩
  have he : z.1 j = z.2 j := of_not_not fun h₁ => away e δ hn (mem_filter.mpr ⟨mem_univ j,h₁⟩) ha
  refine mem_filter.mpr ⟨mem_univ _,fun hw => ?_⟩
  have hk := (h j).2
  rw [diffAt,diffAt,he,hw,sub_self,sub_self,sub_self] at hk
  exact (mul_ne_zero (show sign s ≠ 0 by cases s <;> simp [sign]) (sub_ne_zero.mpr hj)) hk.symm

theorem rises [Nonempty I] (h : agrees e z w s (dst δ a) (src δ a)) (hne : z ≠ w)
    (hn : ¬ adjacent e δ z a) : cover e δ z + 1 ≤ cover e δ w := by
  obtain ⟨j,hj,ha⟩ := created e δ h hne hn
  obtain ⟨C,hc,hs⟩ := attain e δ w
  obtain ⟨b,hb,hj'⟩ := hs j hj
  have hd : shields e δ z (C.erase b) := by
    intro k hk
    obtain ⟨c,hc',ht⟩ := hs k ((stays e δ h (away e δ hn hk)).mp hk)
    refine ⟨c,mem_erase.mpr ⟨?_,hc'⟩,ht⟩
    rintro rfl
    apply hn
    refine ⟨k,hk,c,ht,?_⟩
    rcases hj' with he|he
    · exact Or.inl (he ▸ ha)
    exact Or.inr (he ▸ ha)
  have hm := minimal e δ hd
  have hl := card_pos.mpr ⟨b,hb⟩
  rw [card_erase_of_mem hb] at hm
  omega

end AH.Census
