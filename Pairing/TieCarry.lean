module

public import Pairing.TieInput
import Mathlib.Tactic.Ring

/-! # Exact comparison of sectors specified by a statistic unchanged under repairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

variable {u v c : E → ℤ} {x y' : E → Off}

variable {G K} {a : ℝ}

theorem Determined.reindex (hd : K.Determined G) (f : Input E → ℝ) :
    HasSum (fun z => K.history G z * f (K.record z)) a ↔
    HasSum (fun r => K.entry G r * f r) a := by
  refine Tensor.move K.record ?_ ?_ ?_
  · apply hd.one.mono
    intro z hz he
    exact hz (mul_eq_zero_of_left he _)
  · intro r hr
    change K.entry G r * f r ≠ 0 at hr
    obtain ⟨z,hz,rfl⟩ := onto (show r ∈ support (K.entry G) from
      fun he => hr (mul_eq_zero_of_left he _))
    refine ⟨z,?_,rfl⟩
    rw [recovers hz] at hr
    exact hr
  intro z hz
  rw [recovers (show K.history G z ≠ 0 from fun he => hz (mul_eq_zero_of_left he _))]

variable (G K) in
def conserved (f : (E → ℤ) → ℝ) :=
  ∀ F u v T J, K.keep G F u v T J → ∀ c, f (c+u) = f (c+v)

theorem Determined.transfer (hd : K.Determined G) (f : (E → ℤ) → ℝ)
    (hf : K.conserved G f) :
    HasSum (fun r => K.entry G r * f (r.2.1+r.2.2))
      (∑ t ∈ base G.n, (∏ e, coeff (G.n e) (t e)) * f t) := by
  refine (hd.reindex (fun r => f (r.2.1+r.2.2))).mp ((K.closed G f).congr_fun ?_)
  rintro ⟨t,T,J,x⟩
  by_cases h : K.history G (t,T,J,x) = 0
  · rw [h,zero_mul,zero_mul]
  have hh := hf _ _ _ _ _ (K.kept G h) (fun e => t e - (x e).1)
  rw [show (fun e => t e - (x e).1) + (fun e => (x e).1) = t from
    funext fun e => sub_add_cancel ..] at hh
  exact congrArg (K.history G (t,T,J,x) * ·) hh

theorem Control.entry_nn {d : I → ℕ} {κ γ : ℝ} (h : K.Control G d κ γ)
    (r : Input E) : 0 ≤ K.entry G r := by
  unfold entry
  split
  · rename_i he
    exact mul_nonneg (h.fixed_pos he.1.1 _).le (prod_nonneg fun _ _ => (packet_pos ..).le)
  rfl

end Kit
end AH.Tie
