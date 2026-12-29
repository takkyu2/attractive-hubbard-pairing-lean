module

public import Pairing.LowTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Shortages for individual labels conditional only on the actual assignment -/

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

variable {J : Type} {S : Finset J} {B T : ℝ}

abbrev Ticket (Y E C : Type) := Tag Y E C × Bool

def draw (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (w : I → Option Bool) (r : I ≃ Y) (i : I) (x : Ticket Y E C) :=
  stake u v p d P i (r i) (w i) x.1 x.2

def near (G : I → C → Prop) (d : Y → C) (w : I → Option Bool) (r : I ≃ Y)
    (i : I) (c : C) := w i = none ∧ G i (d (r i)) ∧ c = d (r i)

def supply (G : I → C → Prop) (d : Y → C) (w : I → Option Bool) (r : I ≃ Y) (c : C) :=
  ∑ i, bit (near G d w r i c)

def atRow (u v : E → C) (p : Bool → C) (G : I → C → Prop) (d : Y → C)
    (w : I → Option Bool) (r : I ≃ Y) (i : I) (x : Ticket Y E C) :=
  match x.1 with
  | .inl _ => False
  | .inr l => near G d w r i (wants u v p x.2 l)

def copiesOf (a : I → Tag Y E C) (b : I → Bool) (x : Ticket Y E C) :=
  ∑ i, bit ((a i,b i) = x)

def addresses (u v : E → C) (p : Bool → C) (x : Ticket Y E C) (c : C) :=
  ∃ l b, x = (.inr l,b) ∧ wants u v p b l = c

def uncouple (I L : Type) : (I → L × Bool) ≃ ((I → L) × (I → Bool)) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun g := fun i => (g.1 i,g.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem paired (F : I → Ticket Y E C → ℝ) (A : (I → Tag Y E C) → (I → Bool) → Prop) :
    (∑ a : I → Tag Y E C, ∑ b : I → Bool, (∏ i, F i (a i,b i)) * bit (A a b)) =
      ∑ f : I → Ticket Y E C, Low.record F f * bit (A (fun i => (f i).1) (fun i => (f i).2)) := by
  rw [← Fintype.sum_prod_type (fun z : (I → Tag Y E C) × (I → Bool) =>
    (∏ i, F i (z.1 i,z.2 i)) * bit (A z.1 z.2))]
  exact (Fintype.sum_equiv (uncouple ..) _ _ (fun _ => rfl)).symm

omit [Fintype I] in
theorem Contract.chance (h : Contract u v p d K P G η) (w : I → Option Bool)
    (r : I ≃ Y) (i : I) (x : Ticket Y E C) (ha : atRow u v p G d w r i x) :
    η * K i (r i) (w i) ≤ draw u v p d P w r i x := by
  rcases x with ⟨y|l,b⟩
  · cases ha
  change near G d w r i (wants u v p b l) at ha
  rw [draw,ha.1]
  exact h.backing i (r i) l b ha.2.1 ha.2.2

end AH.Label
