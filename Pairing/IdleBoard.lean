module

public import Pairing.RareLetter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Time edges without observations and endpoints of observation windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Census
open GibbsTrace Wire

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : SqR ι} {β : ℝ}

theorem silence (ha : A.IsSymm) (β : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N = m+m →
    Priced m (2*total A β) 1 (stepM A (dt N*β)) := by
  have hz := total_pos ha.eq β
  have he := (continuous_id.matrix_trace.tendsto _).comp (step_tends A β)
  have hb : (thermal A β).trace < 2*total A β := by
    change total A β < _
    linarith
  filter_upwards [he.eventually (ge_mem_nhds hb)] with N hn m hm
  apply priced_symm _ (step_symm A ha _) (by norm_num)
  rw [← hm,one_pow,one_mul]
  exact hn

theorem rim_price (ha : A.IsSymm) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (P Q : SqR ι), N = m+m →
    Bound P 1 → Bound Q 1 →
    Priced m (2*total A β) 4 (P * stepM A (dt N*β) * Q) := by
  let d := ∑ i, ∑ j, |A i j|
  have hd : Bound (-A) d := by
    apply Bound.neg
    constructor
    · intro i
      exact single_le_sum (f := fun k => ∑ j, |A k j|) (fun k _ => by positivity) (mem_univ i)
    intro i
    unfold d
    rw [sum_comm]
    exact single_le_sum (f := fun k => ∑ j, |A j k|) (fun k _ => by positivity) (mem_univ i)
  have hz := total_pos ha.eq β
  have he := (dt_zero.mul_const β).mul_const d
  rw [zero_mul,zero_mul] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),rare ι
    (show 0 < 2*total A β by positivity) (show (1:ℝ) < 2 by norm_num)]
    with N hn hh m P Q hm hp hq
  have hs : Bound (stepM A (dt N*β)) 2 :=
    ((unit_bound _).add (hd.smul (show 0 ≤ dt N*β by unfold dt; positivity))).mono
      (by change dt N * β * d ≤ 1 at hn; linarith)
  rw [show (4:ℝ) = 2*2 by norm_num]
  apply hh m _ _ hm (by norm_num)
  simpa only [one_mul,mul_one] using (hp.mul hs zero_le_one (by norm_num)).mul hq
    (by norm_num) zero_le_one

omit [Nonempty ι] in
theorem null_price {Z p : ℝ} (m : ℕ) (hm : 0 < m) (hz : 0 ≤ Z) :
    Priced (ι := ι) m Z p 0 :=
  ⟨0,by simp,by simp [zero_pow hm.ne',hz]⟩

end AH.Census
