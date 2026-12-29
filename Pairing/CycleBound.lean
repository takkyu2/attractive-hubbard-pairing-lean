module

public import Pairing.History
public import Pairing.Incident
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A trace Hölder bound with independently scaled time slices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} {Z : ℝ}
  {A : SqR ι} {u : Finset (SqR ι)}

theorem prod_word {k : ℕ} {B : Fin k → SqR ι} (h : ∀ i, B i ∈ u) :
    (List.ofFn B).prod ∈ Board.words u k := by
  induction k with
  | zero => simpa using (Board.zero (s := u))
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact Board.succ.mpr ⟨_,h 0,_,ih (fun i => h i.succ),rfl⟩

theorem word_upper (hm : 0 < m) (hw : A ∈ Board.words u (m+m))
    (h : ∀ a ∈ u, ((a*aᵀ)^m).trace ≤ Z) : A.trace ≤ Z := by
  let s := u ∪ u.image Matrix.transpose
  have hs : Board.Stable s := by
    intro a ha
    rcases mem_union.mp ha with hu|hu
    · exact mem_union.mpr (.inr (mem_image_of_mem _ hu))
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    rw [transpose_transpose]
    exact mem_union.mpr (.inl hb)
  have incl {k : ℕ} {x : SqR ι} (hx : x ∈ Board.words u k) : x ∈ Board.words s k := by
    induction k generalizing x with
    | zero => rw [Board.words] at hx ⊢; exact hx
    | succ k ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := Board.succ.mp hx
      exact Board.succ.mpr ⟨_,mem_union.mpr (.inl ha),_,ih hb,rfl⟩
  obtain ⟨a,ha,hv⟩ := Board.maximum hs hm (incl hw)
  apply hv.trans
  rcases mem_union.mp ha with he|he
  · exact h a he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  rw [transpose_transpose,trace_switch_pow]
  exact h b hb

theorem abs_cycle {B : Coord n → SqR ι} (hn : side n = m+m) (hm : 0 < m)
    (h : ∀ k, (((B k)*(B k)ᵀ)^m).trace ≤ Z) : |(cycleProd B).trace| ≤ Z := by
  let s := univ.image B
  let t := s ∪ s.image Neg.neg
  have hs (a : SqR ι) (ha : a ∈ s) : ((a*aᵀ)^m).trace ≤ Z := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    exact h k
  have ht (a : SqR ι) (ha : a ∈ t) : ((a*aᵀ)^m).trace ≤ Z := by
    rcases mem_union.mp ha with e|e
    · exact hs _ e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp e
    rw [transpose_neg,neg_mul_neg]
    exact hs _ hb
  have hw : cycleProd B ∈ Board.words t (side n) :=
    prod_word fun i => mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ _)))
  have hw' : -cycleProd B ∈ Board.words t (side n) := by
    rw [cycleProd,List.ofFn_succ,List.prod_cons,← neg_mul]
    exact Board.succ.mpr ⟨_,mem_union.mpr (.inr (mem_image_of_mem _ (mem_image_of_mem _
      (mem_univ _)))),_,prod_word (fun _ => mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ _)))),rfl⟩
  rw [hn] at hw hw'
  exact abs_le.mpr ⟨neg_le.mp (by rw [← trace_neg]; exact word_upper hm hw' ht),word_upper hm hw ht⟩

def Priced (m : ℕ) (Z p : ℝ) (A : SqR ι) : Prop :=
  ∃ B, A = p • B ∧ ((B*Bᵀ)^m).trace ≤ Z

theorem priced_cycle {A : Coord n → SqR ι} {p : Coord n → ℝ} (hn : side n = m+m)
    (hm : 0 < m) (hp : ∀ k, 0 ≤ p k) (h : ∀ k, Priced m Z (p k) (A k)) :
    |(cycleProd A).trace| ≤ Z * ∏ k, p k := by
  choose B he hb using h
  have hs : (cycleProd A).trace = (∏ k, p k) * (cycleProd B).trace := by
    rw [cycle_trace,cycle_trace,Finset.mul_sum]
    exact sum_congr rfl fun f _ => by simp only [he,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
  have h0 := prod_nonneg (s := univ) fun k _ => hp k
  rw [hs,abs_mul,abs_of_nonneg h0,mul_comm Z]
  exact mul_le_mul_of_nonneg_left (abs_cycle hn hm hb) h0

theorem power_bound {r : ℝ} (h : Bound A r) (hr : 0 ≤ r) (k : ℕ) : Bound (A^k) (r^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact unit_bound _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (by positivity) hr

omit [DecidableEq ι] in
theorem trace_bound {r : ℝ} (h : Bound A r) : A.trace ≤ Fintype.card ι * r := by
  rw [Matrix.trace,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans ((single_le_sum (fun j _ => abs_nonneg (A i j)) (mem_univ i)).trans (h.1 i))

theorem priced_small {p : ℝ} (hp : 0 < p)
    (hz : Fintype.card ι * (1/2:ℝ)^(m+m) ≤ Z) (ha : Bound A (p*(1/2))) :
    Priced m Z p A := by
  let B := p⁻¹ • A
  have hb : Bound B (1/2) := by
    simpa only [inv_mul_cancel_left₀ hp.ne'] using ha.smul (inv_nonneg.mpr hp.le)
  refine ⟨B,(smul_inv_smul₀ hp.ne' A).symm,?_⟩
  have hh := trace_bound (power_bound (hb.mul hb.transp (by norm_num) (by norm_num)) (by norm_num) m)
  rw [mul_pow,← pow_add] at hh
  exact hh.trans hz

end AH.Wire
