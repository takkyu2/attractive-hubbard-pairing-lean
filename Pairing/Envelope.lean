module

public import Pairing.PinModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A two-colour Cauchy bound retaining an absolute value at every record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Records
open GibbsTrace Wire

variable {ι α γ : Type}

inductive Cover : Doubled ι → Doubled ι → Doubled ι → Prop where
  | atom (X Y : SqR ι) : Cover (X ⊗ₖ Y) (X ⊗ₖ X) (Y ⊗ₖ Y)
  | zero : Cover 0 0 0
  | add {T P Q T' P' Q'} : Cover T P Q → Cover T' P' Q' → Cover (T+T') (P+P') (Q+Q')
  | smul {T P Q} {r : ℝ} : 0 ≤ r → Cover T P Q → Cover (r • T) (r • P) (r • Q)
  | neg {T P Q} : Cover T P Q → Cover (-T) P Q

variable {T P Q : Doubled ι} [Fintype ι]

theorem Cover.mul {T' P' Q' : Doubled ι} (h : Cover T P Q) (h' : Cover T' P' Q') :
    Cover (T*T') (P*P') (Q*Q') := by
  induction h with
  | atom X Y =>
    induction h' with
    | atom U V => simp only [← mul_kronecker_mul]; exact .atom _ _
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ i j => simp only [Matrix.mul_add]; exact i.add j
    | smul hr _ i => simp only [Matrix.mul_smul]; exact .smul hr i
    | neg _ i => rw [mul_neg]; exact i.neg
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ i j => simp only [Matrix.add_mul]; exact i.add j
  | smul hr _ i => simp only [Matrix.smul_mul]; exact .smul hr i
  | neg _ i => rw [neg_mul]; exact i.neg

def Strong [Fintype γ] (A : γ → Doubled ι) (U V : Doubled ι) :=
  ∀ X Y : SqR ι, 2 * ∑ j, |(X ⊗ₖ Y * A j).trace| ≤
    (X ⊗ₖ X * U).trace + (Y ⊗ₖ Y * V).trace

variable [Fintype γ] {A : γ → Doubled ι} {U V : Doubled ι}

theorem Cover.prepend (h : Cover T P Q) (ha : Strong A U V)
    (X Y : SqR ι) :
    2 * ∑ j, |(X ⊗ₖ Y * T * A j).trace| ≤
    (X ⊗ₖ X * P * U).trace + (Y ⊗ₖ Y * Q * V).trace := by
  induction h with
  | atom R S => simp only [← mul_kronecker_mul]; exact ha (X*R) (Y*S)
  | zero => simp
  | @add T P Q T' P' Q' _ _ i j =>
    have he := sum_le_sum (s := univ) fun k _ =>
      abs_add_le (X ⊗ₖ Y * T * A k).trace (X ⊗ₖ Y * T' * A k).trace
    simp only [Matrix.mul_add,Matrix.add_mul,trace_add,sum_add_distrib] at he ⊢
    linarith only [he,i,j]
  | smul hr _ i =>
    simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg hr,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left i hr]
  | neg _ i =>
    simp only [mul_neg,neg_mul,trace_neg,abs_neg]
    exact i

def Envelope [Fintype α] (S : α → Doubled ι) (P Q : Doubled ι) :=
  ∃ p q : α → Doubled ι, (∀ a, Cover (S a) (p a) (q a)) ∧ P = ∑ a, p a ∧ Q = ∑ a, q a

omit [Fintype ι] in
theorem envelope_one {S : Option α → Doubled ι} [Fintype α] (hz : ∀ i, S (some i) = 0)
    (h : Cover (S none) P Q) : Envelope S P Q := by
  refine ⟨fun i => if i = none then P else 0,fun i => if i = none then Q else 0,?_,
    by simp,by simp⟩
  rintro (_|i)
  · exact h
  simp only [hz,reduceCtorEq,↓reduceIte]
  exact .zero

omit [Fintype ι] in
theorem Envelope.surround [Fintype α] {S : α → Doubled ι} (h : Envelope S P Q)
    {B C D B' C' D' : Doubled ι} [Fintype ι] (k : Cover B C D) (l : Cover B' C' D') :
    Envelope (fun i => B*S i*B') (C*P*C') (D*Q*D') := by
  obtain ⟨p,q,h,rfl,rfl⟩ := h
  exact ⟨_,_,fun i => (k.mul (h i)).mul l,by rw [Finset.mul_sum,Finset.sum_mul],
    by rw [Finset.mul_sum,Finset.sum_mul]⟩

variable [Fintype α]

theorem Envelope.prepend {S : α → Doubled ι} (h : Envelope S P Q) (ha : Strong A U V) :
    Strong (fun j : α × γ => S j.1 * A j.2) (P*U) (Q*V) := by
  obtain ⟨p,q,h,rfl,rfl⟩ := h
  intro X Y
  have he := sum_le_sum (s := univ) fun i _ => (h i).prepend ha X Y
  rw [Fintype.sum_prod_type]
  simpa only [← Finset.mul_sum,sum_add_distrib,← trace_sum,← Finset.sum_mul,
    mul_assoc] using he

variable [DecidableEq ι]

theorem strong_empty (γ : Type) [Fintype γ] [Unique γ] :
    Strong (fun _ : γ => (1 : Doubled ι)) 1 1 := by
  intro X Y
  simp only [mul_one,trace_kronecker,Fintype.sum_unique,abs_mul]
  nlinarith only [sq_nonneg (|X.trace|-|Y.trace|),sq_abs X.trace,sq_abs Y.trace]

theorem strong_product {k : ℕ} {S : Fin k → α → Doubled ι} {p q : Fin k → Doubled ι}
    (h : ∀ i, Envelope (S i) (p i) (q i)) :
    Strong (fun j : Fin k → α => (List.ofFn fun i => S i (j i)).prod)
      (List.ofFn p).prod (List.ofFn q).prod := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact strong_empty _
  | succ k ih =>
    have he := (h 0).prepend (ih (fun i => h i.succ))
    intro X Y
    rw [← Equiv.sum_comp (Fin.consEquiv (n := k) fun _ => α)]
    simp only [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    exact he X Y

theorem envelope_cycle {n m : ℕ} {S : Coord n → α → Doubled ι} {p q : Coord n → Doubled ι}
    {a : Coord n → ℝ} {z : ℝ} (hn : side n = m+m) (hm : 0 < m) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, Envelope (S i) (p i) (q i))
    (hp : ∀ i, Priced m z (a i) (p i)) (hq : ∀ i, Priced m z (a i) (q i)) :
    ∑ j : Coord n → α, |(cycleProd (fun i => S i (j i))).trace| ≤ z * ∏ i, a i := by
  have he := strong_product (fun i : Fin (side n) => h (zIndex n i)) 1 1
  simp only [one_kronecker_one,one_mul] at he
  have hp' := (le_abs_self _).trans (priced_cycle hn hm ha hp)
  have hq' := (le_abs_self _).trans (priced_cycle hn hm ha hq)
  rw [← Equiv.sum_comp ((zIndex n).arrowCongr (Equiv.refl α))]
  have hs (j : Fin (side n) → α) : (fun i => (S i)
      (((zIndex n).arrowCongr (Equiv.refl α)) j i)) ∘ zIndex n =
      fun i => S (zIndex n i) (j i) := by ext i; simp
  simp only [cycleProd,hs]
  simp only [cycleProd, Function.comp_def] at hp' hq'
  linarith only [he,hp',hq']

end AH.Records
