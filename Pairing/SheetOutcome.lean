module

public import Pairing.SheetStake
public import Pairing.SheetBias
public import Pairing.SheetPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite binomial endpoints for the winding and dipole inequalities -/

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

def invested (G : Dial (Bond n)) (D : Site n → ℝ) (T : Trial w bgt) :=
  ∑' r, portion G (atDemand D) r * stake G T r

theorem invested_cap (hr : Ready G γ) (D : Site n → ℝ) (T : Trial w bgt) :
    invested G D T ≤ 2 * binTotal G.n D := by
  refine hasSum_le (fun r => ?_) (hr.staked T (atDemand D)).sum.hasSum
    ((total_sector hr.positive D).mul_left 2)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (stake_le ..) ((hr.mass_part _).nn r)

theorem open_two (hr : Ready G γ) (D : Site n → ℝ) (x : Site n) :
    invested G D (thin x).trial ≤ binTotal G.n (D + chargePair x) + binTotal G.n (D - chargePair x) := by
  by_cases he : x = 0
  · subst x
    rw [show chargePair (0 : Site n) = 0 by ext; simp [chargePair],add_zero,sub_zero,← two_mul]
    exact invested_cap hr D _
  exact dipole hr D he

theorem wind_two (hr : Ready G γ) (D : Site n → ℝ) (d : Bool) (b : ℝ) :
    invested G D (around n d) ≤ 16 * windMass G.n D d b := by
  obtain ⟨j,hj⟩ := loss hr D d b
  exact (turn_pay hr D d j).trans (by linarith)

def closedMass (G : Dial (Bond n)) (D : Site n → ℝ) (r : Ledger n) :=
  portion G (atDemand D) r

theorem closed_eq (G : Dial (Bond n)) (D : Site n → ℝ) (r : Ledger n) :
    closedMass G D r = sector G D r := by
  by_cases he : demand (r.2.1+r.2.2) = D <;>
    simp [closedMass,portion,atDemand,value,sector,bit,he]

theorem opened (G : Dial (Bond n)) (D : Site n → ℝ) (T : Trial w bgt) :
    invested G D T = reward bgt *
      ∑' r, closedMass G D r * prize T (mask (readSet G.m G.h r.1 r.2.2)) := by
  rw [invested,← tsum_mul_left]
  exact tsum_congr fun r => by rw [closedMass,stake]; ring

end AH.Park
