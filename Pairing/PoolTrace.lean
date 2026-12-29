module

public import Pairing.PoolGain
public import Pairing.TieFunds
import Mathlib.Tactic.Ring

/-! # Putting the statistics back on the input ledger -/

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

variable {Ω : Type} {μ : Mean Ω} {dials : Ω → Dial (Bond n)} {tags₀ : Ω → Field n}

abbrev Logbook (n : ℕ) := Kit.Trace (Bond n) (Piece n)

theorem trace_demand {z : Logbook n} (hz : (model G).history G z ≠ 0) :
    demand (value ((model G).record z)) = demand z.1 := by
  obtain ⟨t,F,J,x⟩ := z
  have h := (model G).kept G hz
  have he := h.add (Kit.divergence Prod.fst tip) (by
    intro i p hp
    change accepts G i p at hp
    change demand (Kit.delta (taken i) p) = 0
    rw [hp.delta,grad_closed]) (fun e => t e - (x e).1)
  rw [show (fun e => t e - (x e).1) + (fun e => (x e).1) = t from
    funext fun _ => sub_add_cancel ..] at he
  exact he

def backing (T : Trial w bgt) (D : Site n → ℝ) (u : Field n) (F : Finset (Bond n)) :=
  bit (atDemand D u) * (low T F * reward bgt)

def debit (T : Trial w bgt) (G : Dial (Bond n)) (D : Site n → ℝ) (r : Ledger n) :=
  bit (atDemand D (value r)) * stake G T r

theorem trace_le (hr : Ready G γ) (D : Site n → ℝ) (T : Trial w bgt) (z : Logbook n) :
    (model G).history G z * backing T D z.1 z.2.1 ≤
      (model G).history G z * debit T G D ((model G).record z) := by
  by_cases hz : (model G).history G z = 0
  · rw [hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left
  · rw [backing,debit,atDemand,atDemand,trace_demand hz,stake]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (low_le T (mask_subset ((model G).kept G hz) hr.positive)) (reward_pos bgt).le)
      (bit_nn _)
  rw [← Kit.recovers hz]
  exact (ensure hr.budget).entry_nn _

theorem trace_sum (hr : Ready G γ) (D : Site n → ℝ) (T : Trial w bgt) :
    HasSum (fun z : Logbook n => (model G).history G z * debit T G D ((model G).record z))
      (invested G D T) := by
  refine ((determined G).reindex (debit T G D)).mpr
    ((hr.staked T (atDemand D)).sum.hasSum.congr_fun ?_)
  intro r
  rw [portion,mass_entry hr.positive,debit,mul_assoc]

end AH.Park
