module

public import Pairing.MistFlag
public import Pairing.ScanCloud
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One scale supplies a positive fraction discounted by its radius -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

def layer (E : Ω → Request n → Prop) (o : Ω) (P : Finset (Site n)) (i : ℕ) :=
  P.filter fun x => E o (i,x)

theorem scale_choice {k : ℕ} {f : ℕ → ℕ} (hk : 0 < k)
    (hs : m ≤ 41*∑ i ∈ range k, f i) :
    ∃ i ∈ range k, m ≤ 82*2^i*f i := by
  by_contra! hn
  have he : ∀ i ∈ range k, 41*(f i:ℝ) < tax 1 i * m := by
    intro i hi
    rw [tax,one_mul,pow_succ,← div_eq_inv_mul,lt_div_iff₀ (by positivity)]
    have ha : (82:ℝ)*2^i*f i < m := by exact_mod_cast hn i hi
    linarith
  have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk.ne') he
  rw [← mul_sum,← sum_mul] at hh
  have ht : ∑ i ∈ range k, tax 1 i ≤ 1 := by
    have hu := tax_tail (β := 1) (by decide) 0 k
    rw [show Ico 0 k = range k by ext; simp] at hu
    convert hu using 1
    norm_num [tax]
  have hu : (m:ℝ) ≤ 41*∑ i ∈ range k, (f i:ℝ) := by exact_mod_cast hs
  exact hu.not_gt (hh.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ht))

theorem pick_layer (hc : Cover X E k) (hp : Park.rich m (X o) P) (hm : m ≤ 41) :
    ∃ i ∈ range k, P.card ≤ 82*2^i*(layer E o P i).card := by
  have he : P ∩ X o ⊆ (range k).biUnion (layer E o P) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    obtain ⟨i,hi⟩ := hc.covers o z hb
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (hc.bound _ _ hi),mem_filter.mpr ⟨ha,hi⟩⟩
  have hl := hp.2.trans (Nat.mul_le_mul hm ((card_le_card he).trans card_biUnion_le))
  have hn := card_pos.mpr hp.1.1
  have hk : 0 < k := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at hl
    simp only [range_zero,sum_empty,mul_zero] at hl
    omega
  exact scale_choice hk hl

end AH.Risk
