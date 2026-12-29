module

public import Pairing.SheetTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison for a dipole at an arbitrary prescribed background divergence -/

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

def changeTest (D : Site n → ℝ) (hx : x ≠ 0) :
    Test (thin x).P (atDemand D) (atDemand (D + chargePair x)) (atDemand (D - chargePair x)) where
  W w := source 0 w - D 0
  rot f w := by simp [rot_source]
  one w := by simp only [map_add,path_unit hx]; ring
  origin u hu := by
    rw [← demand_at,show demand u = D from hu,sub_self]
  plus u v hu f he := by
    funext y
    rw [demand_at,he,map_add,via_source,Path.unit,← demand_at,show demand u = D from hu]
    simp
  minus u v hu f he := by
    funext y
    rw [demand_at,he,map_add,via_source,Path.unit,← demand_at,show demand u = D from hu]
    simp [sub_eq_add_neg]

def binTotal (N : Bond n → ℕ) (D : Site n → ℝ) :=
  ∑ t ∈ Tie.base N, Tie.weight Prod.fst tip N D t

theorem dipole (hr : Ready G γ) (D : Site n → ℝ) (hx : x ≠ 0) :
    (∑' r, portion G (atDemand D) r * stake G (thin x).trial r) ≤
      binTotal G.n (D + chargePair x) + binTotal G.n (D - chargePair x) :=
  (eval_pay (thin x).trial (changeTest D hx) hr (thin x).full (thin_bound x)).trans_eq
    (congrArg₂ (·+·) (total_sector hr.positive _).tsum_eq (total_sector hr.positive _).tsum_eq)

end AH.Park
