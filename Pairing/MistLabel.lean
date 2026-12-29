module

public import Pairing.MistLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Enumerating all pairs of source scales and witness counts inside one larger ball -/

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

def trip (E : Ω → Request n → Prop) (x : Site n) (j i k : ℕ) (o : Ω) :=
  0 < k ∧ index i k = j ∧ chain E o i k (fits x (2^j)) x (2*(width i*k))

def promoted (E : Ω → Request n → Prop) (o : Ω) (a : Request n) :=
  ∃ i ∈ range (a.1+1), ∃ k ∈ range (a.1+1), trip E a.2 a.1 i k o

theorem trip_le (hb : Bound μ E (reserveFor δ) (fits x (2^j)) V c) (i k : ℕ) :
    μ (fun o => bit (trip E x j i k o) * V o) ≤ tax (δ+2) j*c := by
  by_cases ht : 0 < k ∧ index i k = j
  · have he := chain_cost hb i k x (2*(width i*k))
    refine (μ.mono (fun o => mul_le_mul_of_nonneg_right
      (bit_mono (fun h : trip E x j i k o => h.2.2)) (hb.nn o))).trans
        (he.trans (mul_le_mul_of_nonneg_right ?_ hb.pos))
    exact (charge_le δ i ht.1).trans_eq (congrArg _ ht.2)
  have hh (o : Ω) : ¬trip E x j i k o := fun h => ht ⟨h.1,h.2.1⟩
  simp only [bit_false (hh _),zero_mul,Mean.const]
  exact mul_nonneg (tax_pos ..).le hb.pos

theorem enum_le (δ j : ℕ) :
    ((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)*tax (δ+2) j) ≤ tax δ j := by
  rw [← mul_assoc]
  have ha : ((j+1:ℕ):ℝ) ≤ 2^(j+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j+1)).le
  apply (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) ha) (tax_pos ..).le).trans
  rw [← pow_add]
  exact twoinv (by nlinarith)

theorem promoted_local (μ : Mean Ω) (E : Ω → Request n → Prop) (δ : ℕ) (a : Request n) :
    Local μ E (reserveFor δ) a.2 (2^a.1) (fun o => promoted E o a) (tax δ a.1) := by
  intro V c hb
  have ht (i) (_ : i ∈ range (a.1+1)) := any_le (μ := μ) (J := range (a.1+1))
    (P := trip E a.2 a.1 i) (g := fun _ => tax (δ+2) a.1*c) hb.nn (fun k _ => trip_le hb i k)
  have he := any_le (μ := μ) (J := range (a.1+1))
    (P := fun i o => ∃ k ∈ range (a.1+1), trip E a.2 a.1 i k o)
    (g := fun _ => ∑ _ ∈ range (a.1+1), tax (δ+2) a.1*c) hb.nn ht
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact enum_le ..) hb.pos)

end AH.Risk
