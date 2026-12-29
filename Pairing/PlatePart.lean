module

public import Pairing.PlateDial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sector comparison at arbitrary exterior divergence and a fixed list -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

variable {P : Book Prod.fst tip (Park.pins a) J} {j : J} {T : Rates η D}
  {w : Stream n} {bgt : ℝ} {A : J → Prop} {idx : Ω → J} {curr : Ω → Park.Field n}

open Park

omit [Fintype J] in
theorem split_part (P : Book Prod.fst tip (pins a) J) (s : Option Bool) (j : J)
    (f : Park.Field n → ℝ) :
    P.part s j f = ∑ t ∈ Tie.base (P.N j), Tie.weight Prod.fst tip (P.N j) (P.due s j) t * f t := by
  rw [Book.part,Route.sector,sum_filter]
  exact sum_congr rfl fun t _ => by
    by_cases he : Tie.div Prod.fst tip t = P.due s j <;> simp [Tie.weight,he,Route.amount]

def prizeAt (T : Rates η D) (P : Book Prod.fst tip (pins a) J)
    (U : Trial w bgt) (j : J) := premium U (T.dial (P.N j))

omit [Fintype J] in
theorem at_pair (hs : T.small (P.N j)) :
    reward (lengthCost a) * P.part none j (prizeAt T P (thin a).trial j) ≤
    P.size (some true) j + P.size (some false) j := by
  rw [split_part,P.due_base]
  have hr := T.ready (P.N j) hs
  apply ((pool_floor hr (P.D j) (thin a).trial).trans (open_two hr _ a)).trans_eq
  simp only [Book.size,split_part,Book.due,(pair_shift a).1,(pair_shift a).2,sub_neg_eq_add,
    mul_one,binTotal,Rates.dial]

omit [Fintype J] in
theorem at_turn (hs : T.small (P.N j)) (d : Bool) (v : ℝ) :
    reward 8 * P.part none j (prizeAt T P (around n d) j) ≤
    16 * P.part none j (fun t => (v + crossings n t d)^2) := by
  rw [split_part,split_part,P.due_base]
  have hr := T.ready (P.N j) hs
  exact (pool_floor hr (P.D j) (around n d)).trans (wind_two hr _ d v)

omit [Fintype J] in
theorem at_most (T : Rates η D) (P : Book Prod.fst tip (pins a) J)
    (U : Trial w bgt) (j : J) (t : Park.Field n) : prizeAt T P U j t ≤ 1 := by
  let M := (T.dial (P.N j)).pool t
  exact (M.mono (fun F => (prize_le U (worst U F)).trans (gain_range ..).2)).trans_eq (M.const _)

end AH.Plate
