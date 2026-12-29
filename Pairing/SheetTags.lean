module

public import Pairing.SheetOutcome
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Comparison of the actual endpoint bijections for the two openings and the centered winding -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

variable {Y : Type} [Fintype Y] {N : Bond n → ℕ}

def pins (x : Site n) (d : Bool) : Site n := if d then x else 0

def need (N : Bond n → ℕ) (b : Y → Site n) (x : Site n) :=
  Tie.quota Prod.fst (pins x) N b

def names (N : Bond n → ℕ) (b : Y → Site n) := Tie.copies (Tie.Task N) b

theorem names_nn (N : Bond n → ℕ) (b : Y → Site n) : 0 ≤ names N b := by
  unfold names Tie.copies
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  exact le_rfl

def sourceWeight (G : Dial (Bond n)) (b : Y → Site n) (x : Site n) (r : Ledger n) :=
  names G.n b * closedMass G (need G.n b x) r

theorem source_law (hh : 0 < G.h) (b : Y → Site n) (x : Site n) :
    HasSum (sourceWeight G b x)
      (endpoints Prod.fst tip (pins x) G.n b none (fun _ => 1)) := by
  have ht := tags (G := G) hh b (pins x) none (fun _ => 1)
  rw [Tie.stay,sub_zero] at ht
  refine ht.congr_fun fun r => ?_
  rw [sourceWeight,names,closed_eq,need,mul_one]

theorem pair_shift (x : Site n) :
    Tie.change (pins x) (some true) = -chargePair x ∧
    Tie.change (pins x) (some false) = chargePair x := by
  constructor <;> rw [Tie.shift] <;> ext y <;>
    simp [pins,Tie.point,chargePair,unitAt,bit,eq_comm,neg_sub] <;> split_ifs <;> rfl

theorem tags_pair (hr : Ready G γ) (b : Y → Site n) (x : Site n) :
    names G.n b * invested G (need G.n b x) (thin x).trial ≤
      ∑ d, endpoints Prod.fst tip (pins x) G.n b (some d) (fun _ => 1) := by
  apply (mul_le_mul_of_nonneg_left (open_two hr _ x) (names_nn ..)).trans_eq
  rw [Fintype.sum_bool,collapse,collapse,(pair_shift x).1,(pair_shift x).2,sub_neg_eq_add,mul_add]
  simp only [names,need,binTotal,mul_one]

theorem tags_wind (hr : Ready G γ) (b : Y → Site n) (x : Site n) (d : Bool) (a : ℝ) :
    names G.n b * invested G (need G.n b x) (around n d) ≤
      16 * endpoints Prod.fst tip (pins x) G.n b none (fun t => (a+crossings n t d)^2) := by
  apply (mul_le_mul_of_nonneg_left (wind_two hr _ d a) (names_nn ..)).trans_eq
  rw [collapse,Tie.stay,sub_zero,mul_left_comm]
  rfl

end AH.Park
