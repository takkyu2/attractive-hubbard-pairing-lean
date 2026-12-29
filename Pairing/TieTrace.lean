module

public import Pairing.TieCancel
public import Pairing.BlockPair

/-! # The closed probability on the full output and correction record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

abbrev Trace (E I : Type) := (E → ℤ) × Finset E × Finset I × (E → Off)
abbrev Input (E : Type) := Finset E × (E → ℤ) × (E → ℤ)

def record (z : Trace E I) : Input E :=
  (K.frozen z.2.2.1 z.2.1,fun e => z.1 e - (z.2.2.2 e).1,fun e => (z.2.2.2 e).2)

def history (z : Trace E I) :=
  if z.1 ∈ base G.n then K.branch G z.1 z.2.2.1 z.2.1 z.2.2.2 else 0

theorem marked (ht : t ∈ base G.n) :
    HasSum (fun z : Finset E × Finset I × (E → Off) => K.history G (t,z))
      (∏ e, coeff (G.n e) (t e)) := by
  rw [← sum_slices G t]
  refine rows univ _ (sliceMass G t) (by simp) fun T _ => ?_
  have he := (K.system G t).identity univ T
  rw [powerset_univ] at he
  have hh : (∑ J, sliceMass G t T * (K.system G t).layer J (K.remnant G t) T) =
      sliceMass G t T := by
    rw [← mul_sum,show (∑ J, (K.system G t).layer J (K.remnant G t) T) = 1 from he,mul_one]
  rw [← hh]
  refine rows univ _ _ (by simp) fun J _ => ?_
  simpa only [history,ht,ite_true] using K.branch_mass G ht J T

theorem closed (f : (E → ℤ) → ℝ) :
    HasSum (fun z : Trace E I => K.history G z * f z.1)
      (∑ t ∈ base G.n, (∏ e, coeff (G.n e) (t e)) * f t) := by
  refine rows (base G.n) _ _ (fun t ht x => ?_) (fun t ht => (K.marked G ht).mul_right (f t))
  simp [history,ht]

theorem active {x : E → Off} (h : K.history G (t,T,J,x) ≠ 0) :
    t ∈ base G.n ∧ K.permit G J T x ∧
    ∀ e ∈ (K.frozen J T)ᶜ, G.trueRange e (t e) (x e) := by
  by_cases ht : t ∈ base G.n
  · simp only [history,ht,ite_true] at h
    by_cases hp : K.permit G J T x
    · rw [K.cancel G ht hp] at h
      exact ⟨ht,hp,fun e he => by
        by_contra hn
        exact h (mul_eq_zero_of_right _ (prod_eq_zero he (show G.free e (t e) (x e) = 0
          from ite_eq_right hn)))⟩
    exact False.elim (h (K.rejected G _ _ _ hp))
  simp [history,ht] at h

end Kit
end AH.Tie
