module

public import Pairing.PolyDrop
public import Pairing.PolyInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparison at a single deleted edge from a bound for its restricted system -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

variable [Fintype X]

def stable (f : Finset X → ℝ) := ∀ T, 0 < f T ∧ box T f (f T * 2^T.card)

theorem cheap {z : ℝ} (h : z ≤ 1/4) : Real.exp z - 1 ≤ 1/2 := by
  have he := mul_le_mul_of_nonneg_right
    ((show 3/4 ≤ -z+1 by linarith only [h]).trans (Real.add_one_le_exp (-z)))
    (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith

omit [Fintype X] in
theorem small_omit (hs : P.Small w) (U : Finset I) (x : X) :
    Real.exp (∑ j ∈ U \ P.omitAt U x, w j) - 1 ≤ 1/2 := by
  apply cheap
  have hh : U \ P.omitAt U x = U.filter (fun i => x ∈ P.ready i) := by
    ext i
    simp only [omitAt,mem_sdiff,mem_filter]
    tauto
  rw [hh]
  exact hs.total U x

def holds (a b : ℝ) := b/2 ≤ a ∧ a ≤ 2*b

theorem factor (hs : P.Small w) (U : Finset I) (x : X)
    (h : stable (P.residual (P.omitAt U x))) (T : Finset X) :
    holds (P.residual U T) (P.residual U (T.erase x)) := by
  let V := P.omitAt U x
  have he : P.apply U (P.residual U) = P.apply V (P.residual V) := by rw [residual,P.eqn,residual,P.eqn]
  have hp := (h T).1
  have hh := P.inverse hs U V (filter_subset ..) _ _ he T _ (h T).2 T Subset.rfl
  rw [Pi.sub_apply,← mul_assoc] at hh
  have ha := (le_of_mul_le_mul_right hh (by positivity : (0:ℝ) < 2^T.card)).trans
    (mul_le_mul_of_nonneg_right (P.small_omit hs U x) hp.le)
  rw [← P.omit_eq U x T]
  unfold V at ha
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  exact ⟨by linarith only [h₁],by linarith only [h₂,hp]⟩

end System
end AH.Cluster
