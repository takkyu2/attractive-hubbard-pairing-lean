module

public import Pairing.SlabEdges
public import Pairing.BalancedBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compare the observation windows to independent clocks only on inspected edges -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {n : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) (S : Finset (Coord n)) (δ : I → X) (z w : Fock J) (a b l u k : ℝ)
  (i : Coord n)

def weightAt (p : Mark J) : ℝ :=
  if i ∈ S then tick z a u p else if p = none then 1 else 0

def billAt := if i ∈ S then bill e δ z w a b l u else pause S z w i

def tiltAt :=
  if i ∈ S then half z a u * half w a u * (if z = w then 1 else k) else 1

def atTime : Op J :=
  if i ∈ S then balanced e δ a b l u k else Matrix.of (fun z w => pause S z w i)

def clocks (z : State J n) (R : Tape n J) :=
  ∏ i, weightAt S (z (i-1)) a (dt (side n)) i (R i)

def boost (z : State J n) := ∏ i, tiltAt S (z (i-1)) (z i) a (dt (side n)) k i

theorem atTime_eq :
    atTime e S δ a b l u k i z w =
    tiltAt S z w a u k i * billAt e S δ z w a b l u i := by
  by_cases hi : i ∈ S
  · simp only [atTime,hi,ite_true,balanced,of_apply,tiltAt,billAt]
    by_cases h : z = w
    · subst w
      have he : moves e δ z z = 0 := by simp [moves,allowed]
      simp [bill,he]
    simp only [bill,h,ite_false,zero_add]
    ring
  simp [atTime,hi,tiltAt,billAt]

variable {a b l u k}

theorem billAt_nn (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : u*a*Fintype.card J ≤ l-1) : 0 ≤ billAt e S δ z w a b l u i := by
  rw [billAt]
  split
  · exact bill_nn _ _ _ _ ha.le hb.le hu.le hl hl' hx
  exact pause_nn ..

theorem weightAt_nn (ha : 0 ≤ a) (hu : 0 ≤ u) (p : Mark J) : 0 ≤ weightAt S z a u i p := by
  unfold weightAt; split
  · exact tick_nn _ ha hu _
  split <;> norm_num

theorem boost_nn (z : State J n) (a : ℝ) (hk : 0 ≤ k) : 0 ≤ boost S a k z := by
  apply prod_nonneg
  intro j _
  unfold tiltAt half
  split_ifs <;> positivity

theorem ticket_ac (b l : ℝ) (ha : 0 < a) (hu : 0 < u) (p : Mark J) :
    weightAt S z a u i p = 0 → ticket e S δ z w a b l u i p = 0 := by
  unfold weightAt ticket
  split
  · exact price_ac _ _ _ _ _ _ ha hu _
  split <;> simp

theorem ticket_bill (b : ℝ) (ha : 0 < a) (hu : 0 < u) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : u*a*Fintype.card J ≤ l-1) :
    ∑ p, ticket e S δ z w a b l u i p ^ 2 / weightAt S z a u i p ≤
      billAt e S δ z w a b l u i ^ 2 := by
  by_cases hi : i ∈ S
  · simp only [hi,ticket,weightAt,billAt,ite_true]
    exact bill_bound e δ z w b ha hu hl hl' hx
  simp [ticket,weightAt,billAt,hi]

end AH.Census
