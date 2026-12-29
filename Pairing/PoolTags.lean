module

public import Pairing.PoolTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Raw bounds on the closed tag law before any averaging -/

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

theorem weighted_test (T : Trial w bgt) (G : Dial (Bond n)) (D : Site n → ℝ) (u : Field n) :
    G.weight u * G.pool u (backing T D u) =
      reward bgt * (Tie.weight Prod.fst tip G.n D u * premium T G u) := by
  unfold backing
  rw [Mean.scale,Mean.scale_right]
  unfold atDemand demand
  by_cases he : Tie.div Prod.fst tip u = D
  · rw [bit_true he,one_mul,Tie.weight,ite_eq_left he]
    unfold Dial.weight premium
    ring
  rw [bit_false he,zero_mul,mul_zero,Tie.weight,ite_eq_right he,zero_mul,mul_zero]

theorem pool_floor (hr : Ready G γ) (D : Site n → ℝ) (T : Trial w bgt) :
    reward bgt * (∑ t ∈ Tie.base G.n, Tie.weight Prod.fst tip G.n D t * premium T G t)
      ≤ invested G D T := by
  have hh := (model G).total_test G (backing T D)
  simp only [weighted_test,← mul_sum] at hh
  exact hasSum_le (trace_le hr D T) hh (trace_sum hr D T)

def backed (T : Trial w bgt) (G : Dial (Bond n)) (b : Y → Site n) (x : Site n) :=
  endpoints Prod.fst tip (pins x) G.n b none (premium T G)

theorem tags_floor (hr : Ready G γ) (b : Y → Site n) (x : Site n) (T : Trial w bgt) :
    reward bgt * backed T G b x ≤ names G.n b * invested G (need G.n b x) T := by
  rw [backed,collapse,Tie.stay,sub_zero,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pool_floor hr _ T) (names_nn ..)

theorem raw_pair (hr : Ready G γ) (b : Y → Site n) (x : Site n) :
    reward (lengthCost x) * backed (thin x).trial G b x ≤
      ∑ d, endpoints Prod.fst tip (pins x) G.n b (some d) (fun _ => 1) :=
  (tags_floor hr b x _).trans (tags_pair hr b x)

theorem raw_wind (hr : Ready G γ) (b : Y → Site n) (x : Site n) (d : Bool) (a : ℝ) :
    reward 8 * backed (around n d) G b x ≤
      16 * endpoints Prod.fst tip (pins x) G.n b none (fun t => (a+crossings n t d)^2) :=
  (tags_floor hr b x _).trans (tags_wind hr b x d a)

end AH.Park
