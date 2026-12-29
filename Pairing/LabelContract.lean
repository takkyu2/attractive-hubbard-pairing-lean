module

public import Pairing.LabelGrant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An interface for independent labeling before the endpoint constraints are summed -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

def gives (u v : E → C) (p : Bool → C) (G : I → C → Prop) (i : I) (l : Tag Y E C) :=
  match l with
  | .inl _ => True
  | .inr a => eligible u v p G i a

structure Contract (u v : E → C) (p : Bool → C) (d : Y → C)
    (K : I → Y → Option Bool → ℝ) (P : I → Tag Y E C → ℝ) (G : I → C → Prop) (η : ℝ) : Prop where
  nonneg : ∀ i y s, 0 ≤ K i y s
  pos : ∀ i l, 0 ≤ P i l
  prob : 0 ≤ η
  closed : ∀ i y, rowTotal u v p d P i y none = K i y none
  bound : ∀ i y s, rowTotal u v p d P i y s ≤ K i y s
  active : ∀ i l, P i l ≠ 0 → gives u v p G i l
  backing : ∀ i y a b, G i (d y) → wants u v p b a = d y →
    η * K i y none ≤ stake u v p d P i y none (.inr a) b

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem wants_eligible {l : Offer E C} (h : G i c) (he : wants u v p z l = c) :
    eligible u v p G i l := by
  rw [← he] at h
  rcases l with c|z|e
  · exact h
  · exact h
  cases z <;> first | exact Or.inl h | exact Or.inr h

omit [Fintype I] in
theorem Terms.contract (h : Terms u v p d K G D α η) :
    Contract u v p d K (quote u v p d K G α) G η := by
  refine ⟨h.nonneg,h.nn,h.prob,Terms.closed u v p d K G α,?_,?_,?_⟩
  · rintro i y (_|z)
    · exact (Terms.closed ..).le
    exact h.opened i y z
  · rintro i (y|l) he
    · trivial
    by_contra hn
    exact he (by rw [quote,bit_false (show ¬eligible u v p G i l from hn),mul_zero])
  intro i y l b hi he
  have ha : allowed (Sum.inr l : Tag Y E C) none := by simp [allowed]
  have hb : accepts d y (ask u v p none b (.inr l)) := by
    rcases l with _|(_|_) <;> simpa [wants,accepts,ask,Tie.exit] using he
  rw [stake,bit_true (And.intro ha hb),quote,bit_true (wants_eligible hi he),mul_one,mul_one]
  exact h.small i y

end AH.Label
