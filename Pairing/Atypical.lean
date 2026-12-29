module

public import Pairing.CellMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Occupation thresholds and the union over the two types of bad cells -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Swarm
open GibbsTrace Spectral Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {A : Op X} {β : ℝ}

def measured (i : Fock X) (x : X) : ℝ :=
  (if i.1 x then 1 else 0) + (if i.2 x then 1 else 0)
def observed (g : Grid δ n) (w : ℕ) [NeZero w] (i : Fock X) (z : X) :=
  Cell.mass g (4*w) (measured i) z

omit [NeZero n] in
theorem mask_potential (hw : 4*w ≤ n) (S : Finset X) (i : Fock X) :
    potential (mask g w S) i = ∑ z ∈ S, observed g w i z := by
  rw [charge_bit]
  exact mask_sum g hw S (measured i)

omit [AddCommGroup X] in
theorem neg_potential (v : X → ℝ) (i : Fock X) :
    potential (-v) i = -potential v i := by
  simp only [charge_bit,Pi.neg_apply,neg_mul,sum_neg_distrib]

omit [AddCommGroup X] in
theorem union_bound (ha : A.IsSymm) (β : ℝ) {S : Finset X}
    (P Q : Fock X → X → Prop) (p : ℝ)
    (hh : ∀ T ∈ S.powerset, prob A β (fun i =>
      (∀ z ∈ T, P i z) ∧ (∀ z ∈ S \ T, Q i z)) ≤ p) :
    prob A β (fun i => ∀ z ∈ S, P i z ∨ Q i z) ≤ (2:ℝ)^S.card * p := by
  let E := fun T : Finset X => fun i => (∀ z ∈ T, P i z) ∧ (∀ z ∈ S \ T, Q i z)
  apply le_trans _ ((sum_le_sum hh).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]))
  unfold prob
  rw [sum_comm (s := S.powerset)]
  apply sum_le_sum
  intro i _
  have hn (T : Finset X) : 0 ≤ @ite ℝ (E T i) (Classical.propDecidable _) (Gibbs A β i i) 0 := by
    split; exact prob_nn β ha _; exact le_rfl
  split
  · rename_i h
    let T := S.filter (P i)
    have ht : T ∈ S.powerset := mem_powerset.mpr (filter_subset _ _)
    have he : E T i := by
      refine ⟨fun z hz => (mem_filter.mp hz).2,?_⟩
      intro z hz
      have h₀ := mem_sdiff.mp hz
      exact (h z h₀.1).resolve_left (fun e => h₀.2 (mem_filter.mpr ⟨h₀.1,e⟩))
    have hw := single_le_sum (fun T _ => hn T) ht
    rw [ite_eq_left he] at hw
    exact hw
  exact sum_nonneg (fun T _ => hn T)

theorem absorb_union {B : ℝ} (hb : 10^21 ≤ B) (k : ℕ) :
    (2:ℝ)^k*Real.exp (-(k*B)/10^20) ≤ Real.exp (-(k*B)/10^21) := by
  have he : (2:ℝ)^k ≤ Real.exp k := by
    have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [mul_one,← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h k
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]

end AH.Swarm
