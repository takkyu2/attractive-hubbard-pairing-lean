module

public import Pairing.SheetSum
import Mathlib.Tactic.Linarith

/-! # A single comparison after summing over the complete set of observations -/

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

variable {B₀ C₀ : Field n → Prop}

def benefit (T : Trial (realFlow p) bgt) (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  prize T (mask (readSet m h F u)) * reward bgt

theorem benefit_nn (T : Trial (realFlow p) bgt) (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :
    0 ≤ benefit T m h F u := mul_nonneg (prize_nn ..) (reward_pos _).le

theorem benefit_le (T : Trial (realFlow p) bgt) (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :
    benefit T m h F u ≤ reward bgt :=
  mul_le_of_le_one_left (reward_pos _).le ((prize_le ..).trans (gain_range ..).2)

theorem pay_all (T : Trial (realFlow p) bgt) (L : Gauge p) (hw : Weight (onField M))
    (ha : ∀ z, A₀ z → L.W (realFlow z) = 0) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hp : ∀ e, (p e).natAbs ≤ 2)
    (hb : ∀ R u, Leaf m h F R p A₀ 1 u → B₀ u)
    (hc : ∀ R u, Leaf m h F R p A₀ (-1) u → C₀ u) :
    (∑' u, onField M u * bit (used m h F A₀ u) * benefit T m h F u) ≤
      amount M (used m h F B₀) + amount M (used m h F C₀) := by
  have he := sum_le_sum (s := univ) (fun R _ => pay_capped T L hw ha hh hm hp F R)
  rw [sum_add_distrib] at he
  exact (sum_home hw m h F A₀ (fun R => prize T (mask R) * reward bgt)).tsum_eq.trans_le
    (he.trans (add_le_add (sum_away hw hb) (sum_away hw hc)))

structure Ready (G : Dial (Bond n)) (γ : ℝ) : Prop where
  positive : 0 < G.h
  capacity : 1000000*G.h ≤ G.m
  soft : G.ζ ≤ softness
  budget : enough G γ

variable {γ : ℝ}

def factor (G : Dial (Bond n)) (F : Finset (Bond n)) (a₀ : Field n) :=
  if Kit.start G F a₀ then (model G).fixedRate G a₀ F else 0

theorem Ready.factor_nn (hr : Ready G γ) (F : Finset (Bond n)) (a₀ : Field n) :
    0 ≤ factor G F a₀ := by
  rw [factor]
  split
  next h => exact (hr.budget.positive F h.1).le
  exact le_rfl

theorem masked (hz : G.ζ ≤ softness) (F : Finset (Bond n)) (a₀ u : Field n)
    (E : Field n → Prop) :
    mass G (F,a₀,u) * bit (E u) =
      factor G F a₀ * (onField (heat G hz F a₀) u * bit (used G.m G.h F E u)) := by
  by_cases hw : works G.m G.h F u
  · simp only [mass,factor,hw,and_true,onField,heat_product hz _ hw.1,used]
    split <;> simp [mul_assoc]
  simp [hw,mass,used,bit]

end AH.Park
