module

public import Pairing.LabelRows
import Mathlib.Tactic.Ring

/-! # Private endpoints, static certificates, two opening colors and edge labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

abbrev Tag (Y E C : Type) := Y ⊕ C ⊕ Bool ⊕ E

def keep (y : Y) : Tag Y E C := .inl y
def cert (c : C) : Tag Y E C := .inr (.inl c)
def pin (d : Bool) : Tag Y E C := .inr (.inr (.inl d))
def link (e : E) : Tag Y E C := .inr (.inr (.inr e))

def edge : Tag Y E C → Option E
  | .inr (.inr (.inr e)) => some e
  | _ => none

def endCell (u v : E → C) (e : E) (b : Bool) := if b then v e else u e

def ask (u v : E → C) (p : Bool → C) (s : Option Bool) (b : Bool) : Tag Y E C → Y ⊕ C
  | .inl y => .inl y
  | .inr (.inl c) => .inr c
  | .inr (.inr (.inl z)) => .inr (Tie.exit p s z)
  | .inr (.inr (.inr e)) => .inr (endCell u v e b)

def accepts (d : Y → C) (y : Y) : Y ⊕ C → Prop
  | .inl z => z = y
  | .inr c => c = d y

def allowed (l : Tag Y E C) (s : Option Bool) := ∀ z, s = some z → l = pin z

omit [Fintype Y] [Fintype E] [Fintype C] in
theorem edge_iff {l : Tag Y E C} {e : E} : edge l = some e ↔ l = link e := by
  rcases l with _|(_|(_|_)) <;> simp [edge,link]

omit [Fintype I] in
theorem prices {M : Type} [AddCommMonoid M] (f : Tag Y E C → M) :
    ∑ l, f l = (∑ y, f (keep y)) + ((∑ c, f (cert c)) +
      ((∑ z, f (pin z)) + ∑ e, f (link e))) := by
  simp only [Fintype.sum_sum_type,keep,cert,pin,link]

end AH.Label
