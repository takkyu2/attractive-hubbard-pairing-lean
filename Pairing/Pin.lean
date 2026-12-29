module

public import Pairing.Localize
public import Pairing.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # A pinned-box inequality in the full electronic Gibbs state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Spectral

section
variable {ι I : Type} [Fintype ι] [Fintype I] {n : ℕ} [NeZero n]

theorem sum_rotate {α γ : Type} [Fintype α] [Fintype γ] (f : ι → ι → α → γ → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ g, f i j a g) = ∑ a, ∑ g, ∑ i, ∑ j, f i j a g := by
  calc
    _ = ∑ i, ∑ a, ∑ g, ∑ j, f i j a g := by
      apply sum_congr rfl; intro i _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem matrix_pin (F : Torus I n → Matrix ι ι ℝ) {y : Torus I n} (hy : F y = 0)
    (x : Torus I n) :
    ((F x)ᵀ * F x).trace ≤ resistance I n *
      ∑ i, ∑ z, ((F (z+axis n i)-F z)ᵀ * (F (z+axis n i)-F z)).trace := by
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    real_difference (fun k => F k j i) x y
  simp only [hy, Matrix.zero_apply,sub_zero,← Finset.mul_sum] at he
  rw [sum_rotate] at he
  simpa only [trace_square,Matrix.sub_apply] using he

end

variable {X I : Type} [Fintype X] [Fintype I] {n : ℕ} [NeZero n]

def projected (A : Op X) (β : ℝ) (P B : Op X) := ev A β (Bᵀ * P * B)

theorem projected_add (A : Op X) (β : ℝ) (P Q B : Op X) :
    projected A β (P+Q) B = projected A β P B + projected A β Q B := by
  rw [projected,Matrix.mul_add,Matrix.add_mul,ev_add]; rfl

variable {A P : Op X}

theorem projected_pos (ha : A.IsSymm) (β : ℝ) (hp : Projection P) (B : Op X) :
    0 ≤ projected A β P B := by
  have h := ev_square ha β (P*B)
  rwa [transpose_mul,hp.t,← mul_assoc,mul_assoc Bᵀ P,hp.sq] at h

theorem projected_pin (ha : A.IsSymm) (β : ℝ) (hp : Projection P) (F : Torus I n → Op X)
    {y : Torus I n} (hy : P * F y = 0) (x : Torus I n) :
    projected A β P (F x) ≤ resistance I n *
      ∑ i, ∑ z, projected A β P (F (z+axis n i)-F z) := by
  obtain ⟨S,hs,_,e⟩ := gibbs_sqrt (ha.smul (-β))
  have he (B : Op X) : projected A β P B =
      ((P*B*S)ᵀ * (P*B*S)).trace / total A β := by
    rw [projected,ev_eq,thermal,e,transpose_mul,transpose_mul,hs.eq,hp.t,
      mul_assoc S,← mul_assoc _ _ S,trace_mul_cycle]
    simp only [mul_assoc, ← mul_assoc P P,hp.sq]
  have h := matrix_pin (fun z => P * F z * S) (y := y) (by rw [hy,zero_mul]) x
  simp only [he,Matrix.mul_sub P,Matrix.sub_mul _ _ S,← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (total_pos ha.eq _).le

theorem box_pin {α : Type} [Fintype α] (ha : A.IsSymm) (β : ℝ)
    (F : Torus I n → X) (u : α → Torus I n) (hu : Function.Injective (F ∘ u)) :
    (∑ v, ev A β (pair (F (u v)) (F (u v)))) ≤
      1 + Fintype.card α * resistance I n *
        (∑ i, ∑ z, ev A β (pairGrad (F (z + axis n i)) (F z))) := by
  let f := F ∘ u
  let G (i : I) (z : Torus I n) := b (F (z+axis n i)) - b (F z)
  let c := (Fintype.card α:ℝ)*resistance I n
  let C (P : Op X) := (∑ v, projected A β P (b (f v))) -
    c * ∑ i, ∑ z, projected A β P (G i z)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (resistance_nonneg ..)
  have hadd (P Q : Op X) : C (P+Q) = C P + C Q := by
    simp only [C,projected_add,sum_add_distrib,mul_add]
    ring
  have pin (x : X) (hx : x ∈ univ.image f) (P : Op X) (p : DiagProj P)
      (h : P * b x = 0) : C P ≤ 0 := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    apply sub_nonpos.mpr
    have k := sum_le_sum (s := univ) fun w _ =>
      projected_pin ha β p.toProjection (fun i => b (F i)) (y := u v) h (u w)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at k
    exact k
  obtain ⟨P,p,e,h⟩ := remove_occupied (univ.image f) hadd pin
  have hlo := at_most_one ha β hu p (fun v => e (f v) (mem_image_of_mem _ (mem_univ v)))
  have hp : C P ≤ 1 := sub_le_self _ (mul_nonneg hc (sum_nonneg fun i _ =>
    sum_nonneg fun z _ => projected_pos ha β p.toProjection (G i z))) |>.trans hlo
  have he := h.trans hp
  simp only [C,projected,mul_one] at he
  exact sub_le_iff_le_add.mp he

end AH
