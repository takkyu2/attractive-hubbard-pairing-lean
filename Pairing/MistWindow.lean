module

public import Pairing.MistBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite union bounds for a window of witness sizes and centers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

theorem any_le {I : Type} {J : Finset I} {P : I → Ω → Prop} {g : I → ℝ}
    (hv : ∀ o, 0 ≤ V o) (he : ∀ a ∈ J, μ (fun o => bit (P a o) * V o) ≤ g a) :
    μ (fun o => bit (∃ a ∈ J, P a o) * V o) ≤ ∑ a ∈ J, g a := by
  refine le_trans ?_ (sum_le_sum he)
  rw [← μ.total (fun a o => bit (P a o) * V o)]
  refine μ.mono fun o => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hv _)
  by_cases hh : ∃ a ∈ J, P a o
  · rw [bit_true hh]
    obtain ⟨a,ha,hp⟩ := hh
    exact (bit_true hp).symm.le.trans (single_le_sum (f := fun a => bit (P a o))
      (fun _ _ => bit_nn _) ha)
  rw [bit_false hh]
  exact sum_nonneg fun _ _ => bit_nn _

def window (E : Ω → Request n → Prop) (x : Site n) (r i k : ℕ) (o : Ω) :=
  ∃ l ∈ Ico i k, ∃ y ∈ disk x r, E o (l,y)

theorem Bound.window_le (h : Bound μ E β S V c) (hβ : 1 ≤ β)
    (hs : ∀ l ∈ Ico i k, ∀ y ∈ disk x r, S (l,y)) :
    μ (fun o => bit (window E x r i k o) * V o) ≤
      (disk x r).card * (2*tax β i) * c := by
  have hl (l) (hl : l ∈ Ico i k) :
      μ (fun o => bit (∃ y ∈ disk x r, E o (l,y)) * V o) ≤
        (disk x r).card * (tax β l * c) := by
    have ht := any_le (μ := μ) (J := disk x r) (P := fun y o => E o (l,y))
      (g := fun _ => tax β l*c) h.nn (fun y hy => h.single (hs l hl y hy))
    rwa [sum_const,nsmul_eq_mul] at ht
  refine le_trans (any_le (P := fun l o => ∃ y ∈ disk x r, E o (l,y))
    (g := fun l => (disk x r).card * (tax β l*c)) h.nn hl) ?_
  rw [← mul_sum,← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tax_tail hβ i k) (Nat.cast_nonneg _)) h.pos

structure Cover (X : Ω → Finset (Site n)) (E : Ω → Request n → Prop) (k : ℕ) : Prop where
  bound : ∀ o a, E o a → a.1 < k
  covers : ∀ o x, x ∈ X o → ∃ i, E o (i,x)

def Thin (μ : Mean Ω) (β : ℕ) (X : Ω → Finset (Site n)) :=
  ∃ E k, Cover X E k ∧ Joint μ E β

end AH.Risk
