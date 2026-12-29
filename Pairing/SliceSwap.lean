module

public import Pairing.SliceSlots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Swapping all the other planes preserves the marked plane and the joint counting measure -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas Stack

variable {I Y E C K : Type} {u v : E → C} {p : Bool → K × C}
  {d : Y → K × C} {r : I ≃ Y} {a : I → Tag Y (K × E) (K × C)}
  {b : I → Bool} {i : I} {k : K}
local notation "A₀" => Tickets u v p d a
local notation "s₀" => slot p d

def hidePlane (k : K) (d : Y → K × C) (r : I ≃ Y) (i : I) :=
  if (d (r i)).1 = k then none else some (r i)

theorem exchange_hide (k : K) (x y : A₀) :
    hidePlane k d (exchangeAt k x y).val.1 = hidePlane k d y.val.1 := by
  funext i
  rw [hidePlane,hidePlane,slot_eq (exchangeAt k x y).property,slot_eq y.property]
  by_cases h : s₀ (a i) = k
  · rw [ite_eq_left h,ite_eq_left h]
  simp [exchangeAt,splice,h]

theorem exchange_twice (k : K) (x y : A₀) :
    exchangeAt k (exchangeAt k x y) (exchangeAt k y x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    by_cases h : s₀ (a i) = k <;> simp [exchangeAt,splice,h]
  funext i
  by_cases h : s₀ (a i) = k <;> simp [exchangeAt,h]

def trade (k : K) : (A₀ × A₀) ≃ (A₀ × A₀) :=
  Involutive.toPerm (fun z => (exchangeAt k z.1 z.2,exchangeAt k z.2 z.1))
    (fun z => Prod.ext (exchange_twice k z.1 z.2) (exchange_twice k z.2 z.1))

variable [Fintype I]

theorem exchange_flow (k : K) (x y : A₀) :
    plane k (flow a (exchangeAt k x y).val.2) = plane k (flow a x.val.2) := by
  funext e
  unfold plane flow current Tie.flow
  apply congrArg Tie.tally
  funext j
  let z := row (group a) (k,e) j
  have he : s₀ (a z.val) = k := by
    rw [edge_iff.mp z.property]
    rfl
  change (if s₀ (a z.val) = k then x.val.2 z.val else y.val.2 z.val) = _
  rw [ite_eq_left he]
  rfl

end AH.Label
