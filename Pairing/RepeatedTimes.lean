module

public import Pairing.ThinSamples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration of a uniform bound that excludes simultaneous observations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fiber

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] {A : ι → Ω → ℝ} {h : ℝ}

variable [DecidableEq ι]

theorem Diffuse.integrate (ha : Diffuse A h) (hh : 0 ≤ h)
    {a b : ℝ} (ha' : 0 ≤ a) (hb : 0 ≤ b) (f : (ι → Ω) → ℝ)
    (good : ∀ x, Function.Injective x → draw A x ≠ 0 → f x ≤ a)
    (bad : ∀ x, f x ≤ b) :
    ∑ x, draw A x * f x ≤ a + Fintype.card ι * (Fintype.card ι * (h*b)) := by
  let G (p : ι × ι × Ω) x := hit (A := A) p.1 p.2.1 p.2.2 x * b
  have hg (x : ι → Ω) : draw A x * f x ≤ draw A x * a + ∑ p, G p x := by
    have hn (p) : 0 ≤ G p x := mul_nonneg (ha.hit_nn ..) hb
    by_cases hu : Function.Injective x
    · apply le_add_of_le_of_nonneg _ (sum_nonneg fun p _ => hn p)
      by_cases hz : draw A x = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (good x hu hz) (ha.draw_nn x)
    unfold Function.Injective at hu
    push Not at hu
    obtain ⟨i,j,he,hnj⟩ := hu
    refine le_add_of_nonneg_of_le (mul_nonneg (ha.draw_nn x) ha') ?_
    refine (mul_le_mul_of_nonneg_left (bad x) (ha.draw_nn x)).trans ?_
    refine le_trans ?_ (single_le_sum (fun p _ => hn p) (mem_univ (i,j,x j)))
    simp [G,hit,he,hnj]
  apply (sum_le_sum (fun x _ => hg x)).trans
  rw [sum_add_distrib,← Finset.sum_mul,sum_comm,Fintype.sum_prod_type]
  refine add_le_add (mul_le_of_le_one_left ha' ha.total) ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  have ht : ∑ s, ∑ x, G (i,j,s) x ≤ ∑ s, A i s * h * b := by
    refine sum_le_sum fun s _ => ?_
    simp only [G,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (ha.hit_bound i j s) hb
  apply ht.trans
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh (ha.sub _)) hb

variable {B : ι → Ω → ℝ}

theorem Diffuse.twice (ha : Diffuse A h) (hb : Diffuse B h) (hh : 0 ≤ h)
    {a b : ℝ} (ha' : 0 ≤ a) (hb' : 0 ≤ b) (f : (ι → Ω) → (ι → Ω) → ℝ)
    (good : ∀ x y, Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
      draw A x * draw B y ≠ 0 → f x y ≤ a)
    (bad : ∀ x y, f x y ≤ b) :
    ∑ x, ∑ y, draw A x * draw B y * f x y ≤
      a + (Fintype.card ι + Fintype.card ι : ℝ) * ((Fintype.card ι + Fintype.card ι : ℝ) * (h*b)) := by
  have he : Diffuse (Sum.elim A B) h := by
    constructor
    · rintro (i|j); exact ha.nn i; exact hb.nn j
    · rintro (i|j); exact ha.sub i; exact hb.sub j
    rintro (i|j); exact ha.cap i; exact hb.cap j
  have hf (x y : ι → Ω) : draw (Sum.elim A B) (Sum.elim x y) = draw A x * draw B y :=
    Fintype.prod_sum_type _
  have hh' := he.integrate hh ha' hb' (fun z => f (z ∘ Sum.inl) (z ∘ Sum.inr)) (by
    intro z
    have e : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := funext fun t => by cases t <;> rfl
    intro hz hx
    rw [e,Sum.elim_injective] at hz
    rw [e,hf] at hx
    exact good _ _ hz.1 hz.2.1 hz.2.2 hx) (fun z => bad _ _)
  have hc := Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ι ι Ω).symm
    (fun z => draw (Sum.elim A B) z * f (z ∘ Sum.inl) (z ∘ Sum.inr))
  rw [Fintype.sum_prod_type] at hc
  change (∑ x, ∑ y, draw (Sum.elim A B) (Sum.elim x y) * f x y) = _ at hc
  simp only [hf] at hc
  rw [hc]
  simpa only [Fintype.card_sum,Nat.cast_add] using! hh'
end AH.Fiber
