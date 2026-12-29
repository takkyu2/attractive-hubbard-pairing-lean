module

public import Pairing.AdmissiblePath
import Mathlib.Tactic.Positivity

/-! # Restricted product experiments on selected discrete times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {ι α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype γ]
  [DecidableEq γ] {m n : ℕ}

def bin (t : Fin m ↪ ι) := univ.image t

omit [Fintype ι] in
theorem select_bin (t : Fin m ↪ ι) {x : Fin m → ℝ} {y : ι → ℝ}
    (h : ∀ i, y (t i) = x i) : ∏ i ∈ bin t, y i = ∏ i, x i := by
  rw [bin,prod_image t.injective.injOn]; simp only [h]

theorem restricted (t : Fin m ↪ ι) (P : ι → α → ℝ) (g : α → γ) (Q : γ → ℝ)
    (hp : ∀ i, ∑ a, P i a = 1)
    (hq : ∀ j c, ∑ a, (if g a = c then P (t j) a else 0) = Q c)
    (f : (Fin m → γ) → ℝ) :
    (∑ R : ι → α, f (fun j => g (R (t j))) * ∏ i, P i (R i)) =
    ∑ Y : Fin m → γ, f Y * ∏ j, Q (Y j) := by
  let G (Y : Fin m → γ) (i : ι) (a : α) :=
    if h : ∃ j, t j = i then (if g a = Y h.choose then P i a else 0) else P i a
  have hg (Y j a) : G Y (t j) a = if g a = Y j then P (t j) a else 0 := by
    have h : ∃ k, t k = t j := ⟨j,rfl⟩
    unfold G
    rw [dite_eq_left h,t.injective h.choose_spec]
  have he (Y) : ∏ j, Q (Y j) = ∑ R : ι → α, ∏ i, G Y i (R i) := by
    rw [← Fintype.prod_sum (f := G Y),← prod_subset (subset_univ (bin t))]
    · exact (select_bin t (fun j => by simp only [hg,hq])).symm
    intro i _ hi
    have hk : ¬∃ j, t j = i := fun h => hi (mem_image.mpr ⟨_,mem_univ _,h.choose_spec⟩)
    simp only [G,dite_eq_right hk,hp]
  simp_rw [he,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin m → γ)))]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_eq_single (fun j => g (R (t j)))]
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ j, t j = i
    · obtain ⟨j,rfl⟩ := hi
      simpa only [ite_true] using! (hg (fun j => g (R (t j))) j (R (t j))).symm
    simp only [G,dite_eq_right hi]
  · intro Y _ hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    change Y j ≠ g (R (t j)) at hj
    rw [prod_eq_zero (mem_univ (t j)) (by rw [hg,ite_eq_right (Ne.symm hj)]),mul_zero]
  simp

end AH.Census
