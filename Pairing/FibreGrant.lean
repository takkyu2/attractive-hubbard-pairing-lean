module

public import Pairing.FibreSnap

/-! # Local price bounds survive arbitrary partial records -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

variable {H : I → Prop} {k : I → Option (Pick Y)} {i : I} {l : Offer E C}

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem from_free (h : eligible u v p (free H k G) i l) :
    (¬ H i ∧ k i = none) ∧ eligible u v p G i l := by
  rcases l with c|z|e
  · exact h
  · exact h
  rcases h with h | h
  · exact ⟨h.1,.inl h.2⟩
  exact ⟨h.1,.inr h.2⟩

omit [Fintype I] [Fintype Y] [Fintype C] in
theorem lock_terms (h : Terms u v p d K G D α η) (H : I → Prop) (k : I → Option (Pick Y)) :
    Terms u v p d (locked H k K) (free H k G) D α η := by
  refine ⟨?_,h.cost,h.prob,h.degree,?_,?_,?_⟩
  · intro i y s
    unfold locked
    split_ifs <;> first | exact h.nonneg _ _ _ | exact le_rfl
  · intro i y
    unfold locked
    split_ifs <;> first | exact h.small _ _ | simpa using h.cost
  · intro i y l b he hw
    obtain ⟨⟨hi,hk⟩,hl⟩ := from_free he
    simp only [locked,ite_eq_right hi,hk,ite_true]
    exact h.grant i y l b hl hw
  rintro i y z ⟨⟨hi,hk⟩,hg⟩ hw
  simp only [locked,ite_eq_right hi,hk,ite_true]
  exact h.source i y z hg hw

omit [Fintype I] [Fintype Y] [Fintype C] in
theorem free_snap (l : I → Pick Y) (c : C) :
    free H (snap H l) G i c ↔ ¬H i ∧ G i c := by
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  exact ite_eq_right h.1

end AH.Fibre
