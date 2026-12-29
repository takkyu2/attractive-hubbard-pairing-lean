module

public import Pairing.TieFew
public import Pairing.TieTrace

/-! # Every bounded test of the observed defect set, integrated at fixed output -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray

variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I]

theorem marked_slice (ht : t ∈ base G.n) (T : Finset E) :
    HasSum (fun z : Finset I × (E → Off) => K.history G (t,T,z)) (sliceMass G t T) := by
  have he := (K.system G t).identity univ T
  rw [powerset_univ] at he
  have hh : (∑ J, sliceMass G t T * (K.system G t).layer J (K.remnant G t) T) =
      sliceMass G t T := by
    rw [← mul_sum,show (∑ J, (K.system G t).layer J (K.remnant G t) T) = 1 from he,mul_one]
  rw [← hh]
  refine rows univ _ _ (by simp) fun J _ => ?_
  simpa only [history,ht,ite_true] using K.branch_mass G ht J T

theorem marked_test (ht : t ∈ base G.n) (f : Finset E → ℝ) :
    HasSum (fun z : Finset E × Finset I × (E → Off) => K.history G (t,z)*f z.1)
      (G.weight t * G.pool t f) := by
  rw [G.pay_pool ht]
  exact rows univ _ (fun T => sliceMass G t T*f T) (by simp)
    (fun T _ => (K.marked_slice G ht T).mul_right _)

theorem total_test (f : (E → ℤ) → Finset E → ℝ) :
    HasSum (fun z : Trace E I => K.history G z * f z.1 z.2.1)
      (∑ t ∈ base G.n, G.weight t * G.pool t (f t)) := by
  refine rows (base G.n) _ _ (fun t ht x => ?_) (fun _ ht => K.marked_test G ht _)
  simp [history,ht]

end Kit
end AH.Tie
