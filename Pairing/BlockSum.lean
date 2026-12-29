module

public import Pairing.BlockSwap
import Mathlib.Tactic.Ring

/-! # Local weighted tests and bounded observables of a product law -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

theorem Pays.single (hp : Law p) (i : E) (F : Ω → ℝ)
    (hf : ∀ x, 0 ≤ F x) (he : HasSum (fun x => p i x * F x) a) :
    Pays p (fun x => F (x i)) a := by
  let w (j : E) (x : Ω) := p j x * if j = i then F x else 1
  let k (j : E) := if j = i then a else 1
  have hk (j : E) : HasSum (w j) (k j) := by
    by_cases hj : j = i
    · subst j; simpa only [w,k,ite_true] using he
    simpa only [w,k,ite_eq_right hj,mul_one] using hp.total j
  have hn (j : E) (x : Ω) : 0 ≤ w j x :=
    mul_nonneg (hp.nn j x) (ite_nonneg (hf x) zero_le_one)
  have h := series_product (D := fun _ => Ω) hk hn
  have hv : ∏ j, k j = a := by simp [k]
  rw [hv] at h
  refine ⟨fun x => hf _,h.congr_fun fun x => ?_⟩
  simp only [w,prod_mul_distrib,den]
  simp

def mean (p : E → Ω → ℝ) (f : (E → Ω) → ℝ) := ∑' x, den p x * f x

theorem Law.bounded (hp : Law p) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ b) :
    Pays p f (mean p f) := by
  refine ⟨hf,Summable.hasSum ?_⟩
  exact Summable.of_nonneg_of_le (fun x => mul_nonneg (hp.weight x) (hf x))
    (fun x => mul_le_mul_of_nonneg_left (hb x) (hp.weight x)) (hp.mass.summable.mul_right _)

theorem Pays.nonneg (hp : Law p) (hf : Pays p f a) : 0 ≤ a :=
  hasSum_le (fun x => mul_nonneg (hp.weight x) (hf.nn x)) hasSum_zero hf.total

theorem Pays.mono (hp : Law p) (hf : Pays p f a) (hg : Pays p g b) (h : ∀ x, f x ≤ g x) :
    a ≤ b :=
  hasSum_le (fun x => mul_le_mul_of_nonneg_left (h x) (hp.weight x)) hf.total hg.total

theorem Pays.le (hp : Law p) (hf : Pays p f a) (hb : ∀ x, f x ≤ b) :
    a ≤ b := by
  simpa only [one_mul] using hasSum_le
    (fun x => mul_le_mul_of_nonneg_left (hb x) (hp.weight x)) hf.total (hp.mass.mul_right b)

end AH.Tensor
