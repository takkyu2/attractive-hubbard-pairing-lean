module

public import Pairing.JastrowCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # From scalar correlation factors to a trial vector with small pair energy -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Jastrow

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]

structure Shape (δ : I → X) (f : X → X → ℝ) (p M : ℝ) : Prop extends Profile f where
  sparse : ∀ x, ∃ D : Finset X, (∀ z, z ∉ D → f x z = 1) ∧ D.card * p ≤ 1/2
  grad : ∀ x i, (∑ z, (f x z - f (x+δ i) z)^2) ≤ 64 / M
  near : ∀ x i, f x (x+δ i) ^ 4 ≤ 8 / M

variable {δ : I → X} {f : X → X → ℝ} {p M : ℝ} (hf : Shape δ f p M)
  (hp : 0 < p) (hm : 1 ≤ M)

local notation "u" => vector f (Real.sqrt p)
local notation "V" => (Fintype.card X:ℝ)
include hf hp

omit [Fintype I] in
theorem trial_count :
    p/2 * (V * mass u) ≤ bracket u (double X) := by
  have he (x : X) : p/2 * mass u ≤ bracket u (pair x x) := by
    obtain ⟨D,h,hD⟩ := hf.sparse x
    have e := occupied_lower (Real.sqrt p) hf.toProfile x h (by rwa [Real.sq_sqrt hp.le])
    rwa [Real.sq_sqrt hp.le] at e
  have h := sum_le_sum (s := univ) fun x _ => he x
  rw [sum_const,card_univ,nsmul_eq_mul,← bracket_sum] at h
  simp only [double,num_eq]
  linarith only [h]

include hm

omit [Fintype I] hm in
theorem trial_link (hs : Simple δ) (x : X) (i : I) :
    bracket u (pairEnergy x (x+δ i)) ≤ (528 * p^2/M) * mass u := by
  obtain ⟨D,hD,h1⟩ := hf.sparse x
  obtain ⟨E,hE,h2⟩ := hf.sparse (x+δ i)
  have e (z : X) (hz : z ∉ D ∪ E) : f x z = f (x+δ i) z := by
    rw [mem_union,not_or] at hz
    rw [hD z hz.1,hE z hz.2]
  have hn : ((D ∪ E).card:ℝ) * (Real.sqrt p)^2 ≤ 1 := by
    rw [Real.sq_sqrt hp.le]
    have he : ((D ∪ E).card:ℝ) ≤ D.card + (E.card:ℝ) := by exact_mod_cast card_union_le D E
    linarith only [h1,h2,mul_le_mul_of_nonneg_right he hp.le]
  have g := gradient_cost (Real.sqrt p) hf.toProfile _ _ _ e hn
  have hxy : x ≠ x+δ i := (show x+δ i ≠ x by simpa using hs.nz i).symm
  have c := both_cap (Real.sqrt p) hf.toProfile hxy
  rw [Real.sq_sqrt hp.le] at g c
  have hu := mass_nonneg u
  have hg := g.trans (mul_le_mul_of_nonneg_left (hf.grad x i) (by positivity))
  have hc := c.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.near x i) (sq_nonneg _)) hu)
  rw [pairEnergy,bracket_add,bracket_add]
  rw [div_eq_mul_inv] at hg hc ⊢
  linarith only [hg,hc]

theorem trial_cost (hs : Simple δ) (hd : Fintype.card I ≤ 3) :
    bracket u (pairK δ) ≤ 1584 * p^2/M * (V * mass u) := by
  have e := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun i _ => trial_link hf hp hs x i
  simp only [sum_const,card_univ,nsmul_eq_mul,← bracket_sum] at e
  apply e.trans
  have hu := mass_nonneg u
  have hd' : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hd
  have hm' := zero_lt_one.trans_le hm
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd'
    (by positivity : 0 ≤ (528*p^2/M)*mass u)) (Nat.cast_nonneg (α := ℝ) (Fintype.card X))).trans_eq
  ring

end AH.Jastrow
