module

public import Pairing.PoolBatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform algebraic and winding floors for mixtures of endpoint assignments -/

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

namespace Batch

structure Correct (H : Batch n I) (x : Site n) : Prop where
  fees : ∀ i, 0 ≤ H.price i
  pos : 0 < H.norm x
  good : ∀ i, ∃ γ, Ready (H.dial i) γ
  size : ∀ i, (H.dial i).δ ≤ Risk.margin Risk.required
  sparse : Safe (H.law x fees pos) (fun z => H.dial z.1) Prod.snd

variable {H : Batch n I}

theorem Correct.backed (h : H.Correct x) (T : Trial w bgt) :
    H.norm x / 2 ≤ H.total x none (fun i => premium T (H.dial i)) := by
  have hh := h.sparse.premium (fun z => h.size z.1) T
  rw [H.law_eq x h.fees h.pos (fun i => premium T (H.dial i)),le_div_iff₀ h.pos] at hh
  linarith

theorem Correct.pair (h : H.Correct x) :
    reward 192 * (1+(QXY.R x:ℝ)) ^ (-(384*softness) : ℝ) * (H.norm x / 2) ≤
      ∑ d, H.total x (some d) (fun _ _ => 1) := by
  rw [← reward_path]
  apply (mul_le_mul_of_nonneg_left (h.backed (thin x).trial) (reward_pos (lengthCost x)).le).trans
  unfold total
  rw [mul_sum,sum_comm (s := (univ : Finset Bool))]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,← mul_sum]
  obtain ⟨γ,hr⟩ := h.good i
  exact mul_le_mul_of_nonneg_left (raw_pair hr (H.destination i) x) (h.fees i)

theorem Correct.wind (h : H.Correct x) (d : Bool) (a : I → ℝ) :
    reward 8 / 32 * H.norm x ≤ H.total x none (fun i t => (a i+crossings n t d)^2) := by
  have hh := mul_le_mul_of_nonneg_left (h.backed (around n d)) (reward_pos 8).le
  have he : reward 8 * H.total x none (fun i => premium (around n d) (H.dial i)) ≤
      16 * H.total x none (fun i t => (a i+crossings n t d)^2) := by
    unfold total
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm,mul_left_comm (16:ℝ)]
    obtain ⟨γ,hr⟩ := h.good i
    exact mul_le_mul_of_nonneg_left (raw_wind hr (H.destination i) x d (a i)) (h.fees i)
  linarith

end Batch
end AH.Park
