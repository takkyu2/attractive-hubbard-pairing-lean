module

public import Pairing.PoolTags
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite mixtures of cells, capacities and external data -/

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

variable {I : Type} [Fintype I]

structure Batch (n : ℕ) (I : Type) where
  Y : I → Type
  finite : ∀ i, Fintype (Y i)
  dial : I → Dial (Bond n)
  price : I → ℝ
  destination : ∀ i, Y i → Site n

attribute [instance] Batch.finite

namespace Batch

variable (H : Batch n I) (x : Site n)

def total (s : Option Bool) (f : I → Field n → ℝ) :=
  ∑ i, H.price i * endpoints Prod.fst tip (pins x) (H.dial i).n (H.destination i) s (f i)

def norm := H.total x none (fun _ _ => 1)

def bill (i : I) (u : Field n) :=
  H.price i * names (H.dial i).n (H.destination i) *
    Tie.weight Prod.fst tip (H.dial i).n (need (H.dial i).n (H.destination i) x) u

def sum (f : I × Field n → ℝ) :=
  ∑ i, ∑ t ∈ Tie.base (H.dial i).n, H.bill x i t * f (i,t)

theorem sum_eq (f : I → Field n → ℝ) :
    H.sum x (fun z => f z.1 z.2) = H.total x none f := by
  refine sum_congr rfl fun i _ => ?_
  rw [collapse,Tie.stay,sub_zero,mul_sum,mul_sum]
  exact sum_congr rfl fun t _ => by simp only [bill,names,need,mul_assoc]

omit [Fintype I] in
theorem bill_nn (hp : ∀ i, 0 ≤ H.price i) (i : I) (u : Field n) :
    0 ≤ H.bill x i u := by
  refine mul_nonneg (mul_nonneg (hp i) (names_nn ..)) ?_
  unfold Tie.weight
  split
  · exact prod_nonneg fun _ _ => Tie.coeff_nn ..
  exact le_rfl

def law (hp : ∀ i, 0 ≤ H.price i) (hz : 0 < H.norm x) : Mean (I × Field n) where
  apply f := H.sum x f / H.norm x
  const a := by
    have he : H.sum x (fun _ => a) = H.norm x * a := by
      rw [norm,← sum_eq]
      simp only [sum,mul_one,sum_mul]
    rw [he,mul_div_cancel_left₀ _ hz.ne']
  add f g := by simp only [sum,mul_add,sum_add_distrib,add_div]
  scale a f := by simp only [sum,mul_left_comm _ a,← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (h (i,t)) (H.bill_nn x hp i t)) hz.le

theorem law_eq (hp : ∀ i, 0 ≤ H.price i) (hz : 0 < H.norm x) (f : I → Field n → ℝ) :
    H.law x hp hz (fun z => f z.1 z.2) = H.total x none f / H.norm x :=
  congrArg (· / H.norm x) (H.sum_eq x f)

end Batch
end AH.Park
