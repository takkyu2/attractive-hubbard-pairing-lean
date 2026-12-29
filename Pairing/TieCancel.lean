module

public import Pairing.TieMatch
import Mathlib.Tactic.Ring

/-! # The residual depends only on the frozen edges. All other factors are free packets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

theorem fixedRate_congr (h : ∀ e ∈ F, t e = y e) :
    K.fixedRate G t F = K.fixedRate G y F := by
  rw [fixedRate,fixedRate,K.remnant_congr G h]
  exact congrArg (· * _) (prod_congr rfl fun e he => by rw [h e he])

theorem cancel (ht : t ∈ base G.n) {x : E → Off} (h : K.permit G J T x) :
    K.branch G t J T x =
      K.fixedRate G t (K.frozen J T) * freeRate G t (K.frozen J T) x := by
  have hs := K.all_in h.1
  have h₁ := K.settle_sets G ht h
  have h₂ := K.settle_rest G (t := t) h
  have hu : (K.frozen J T)ᶜ = K.region J ∪ Tᶜ := by
    ext e
    by_cases he : e ∈ T
    · simp [frozen,he]
    simp [frozen,he]
  have hd : Disjoint (K.region J) Tᶜ :=
    disjoint_left.mpr fun _ he h' => (mem_compl.mp h') (hs he)
  rw [branch,ite_eq_left h.1,insideWeight,den,← prod_mul_prod_compl T,
    ← prod_sdiff hs,← prod_sdiff hs (f := fun e => G.defect e (t e)),fixedRate,
    freeRate,hu,prod_union hd,← h₁,← h₂.2]
  conv_rhs => rw [← one_mul (_ * _),← h₂.1]
  unfold frozen
  ring

variable {G K} {d : I → ℕ} {κ γ : ℝ}

theorem Control.remnant_pos (h : K.Control G d κ γ) (ht : t ∈ base G.n) (F : Finset E) :
    0 < K.remnant G t F :=
  (((K.system G t).positive (h.small ht) univ).1 F).1

theorem Control.fixed_pos (h : K.Control G d κ γ) (ht : t ∈ base G.n) (F : Finset E) :
    0 < K.fixedRate G t F :=
  mul_pos (prod_pos fun e _ => G.defect_pos ht e) (h.remnant_pos ht F)

theorem Control.nonnegative (h : K.Control G d κ γ) (ht : t ∈ base G.n)
    (J : Finset I) (T : Finset E) (x : E → Off) : 0 ≤ K.branch G t J T x := by
  by_cases he : K.permit G J T x
  · rw [K.cancel G ht he]
    exact mul_nonneg (h.fixed_pos ht _).le (prod_nonneg fun _ _ => G.free_nn ..)
  rw [K.rejected G J T x he]

end Kit
end AH.Tie
