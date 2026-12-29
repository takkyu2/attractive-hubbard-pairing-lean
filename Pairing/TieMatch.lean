module

public import Pairing.TiePartition
import Mathlib.Tactic.Ring

/-! # Canceling the auxiliary sampling law on the three disjoint kinds of edges -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

def permit (J : Finset I) (T : Finset E) (x : E → Off) :=
  K.legal J T ∧ (∀ i ∈ J, K.takes i x) ∧ (∀ e ∈ K.frozen J T, x e = 0) ∧
    ∀ e ∈ Tᶜ, (x e).1 = (x e).2 ∧ (x e).2 ∈ core G.h

def fixedRate (t : E → ℤ) (F : Finset E) :=
  (∏ e ∈ F, G.defect e (t e)) * K.remnant G t F

def freeRate (t : E → ℤ) (F : Finset E) (x : E → Off) :=
  ∏ e ∈ Fᶜ, G.free e (t e) (x e)

theorem rejected (J : Finset I) (T : Finset E) (x : E → Off) (h : ¬ K.permit G J T x) :
    K.branch G t J T x = 0 := by
  unfold permit at h
  rw [branch]
  split
  next hj =>
    rw [insideWeight]
    by_cases h₁ : ∀ i ∈ J, K.takes i x
    · by_cases h₂ : ∀ e ∈ K.frozen J T, x e = 0
      · have hn : ¬ ∀ e ∈ Tᶜ, (x e).1 = (x e).2 ∧ (x e).2 ∈ core G.h :=
          fun h₃ => h ⟨hj,h₁,h₂,h₃⟩
        obtain ⟨e,he,he'⟩ := not_forall₂.mp hn
        rw [prod_eq_zero he (show G.plain e (t e) (x e) = 0 from ite_eq_right he')]
        ring
      obtain ⟨e,he,he'⟩ := not_forall₂.mp h₂
      rw [prod_eq_zero he (show G.still e (x e) = 0 from ite_eq_right he')]
      ring
    obtain ⟨i,hi,hi'⟩ := not_forall₂.mp h₁
    rw [prod_eq_zero hi (show K.sample G t i x = 0 from ite_eq_right hi')]
    ring
  rfl

omit [Fintype I] in
theorem settle_sets (ht : t ∈ base G.n) {x : E → Off} (h : K.permit G J T x) :
    (∏ e ∈ K.region J, G.defect e (t e)) * (∏ e ∈ K.region J, G.baseline e (x e)) *
      (∏ i ∈ J, K.sample G t i x) = ∏ e ∈ K.region J, G.free e (t e) (x e) := by
  have he : ∏ i ∈ J, K.sample G t i x = ∏ e ∈ K.region J, G.charge e (t e) (x e) := by
    rw [region,prod_biUnion]
    · exact prod_congr rfl fun i hi => ite_eq_left (h.2.1 i hi)
    exact fun i hi j hj => K.clear h.1 i hi j hj
  rw [he,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun e _ => G.settle ht e (x e)

omit [Fintype I] in
theorem settle_rest {x : E → Off} (h : K.permit G J T x) :
    (∏ e ∈ K.frozen J T, G.baseline e (x e)) * (∏ e ∈ K.frozen J T, G.still e (x e)) = 1 ∧
    (∏ e ∈ Tᶜ, G.baseline e (x e)) * (∏ e ∈ Tᶜ, G.plain e (t e) (x e)) =
      ∏ e ∈ Tᶜ, G.free e (t e) (x e) := by
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact ⟨prod_eq_one fun e he => (G.still_eq ..).trans (ite_eq_left (h.2.2.1 e he)),
    prod_congr rfl fun e he => (G.plain_eq ..).trans (ite_eq_left (h.2.2.2 e he))⟩

end Kit
end AH.Tie
