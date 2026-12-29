module

public import Pairing.Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing squared cutoff functions on any disjoint family of boxes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Split Cell

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {S : Finset X}

def Covers (g : Grid δ n) (w : ℕ) (z x : X) := x ∈ Set.range (box g (4*w) z)

def Separate (g : Grid δ n) (w : ℕ) (S : Finset X) :=
  ∀ z ∈ S, ∀ y ∈ S, ∀ x, Covers g w z x → Covers g w y x → z = y

def mask (g : Grid δ n) (w : ℕ) (S : Finset X) (x : X) : ℝ :=
  ∑ z ∈ S, if Covers g w z x then 1 else 0

def blanket (g : Grid δ n) (w : ℕ) (S : Finset X) (x : X) :=
  ∑ z ∈ S, (sink g w z x)^2

omit [Fintype I] [Nonempty I] [NeZero n] [NeZero w] in
theorem mask_val (h : Separate g w S) (x : X) :
    0 ≤ mask g w S x ∧ mask g w S x ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  by_cases he : ∃ z ∈ S, Covers g w z x
  · obtain ⟨z,hz,hx⟩ := he
    rw [mask,sum_eq_single_of_mem z hz,ite_eq_left hx]
    intro y hy hn
    exact ite_eq_right fun e => hn (h y hy z hz x e hx)
  push Not at he
  simp [mask,sum_eq_zero (fun z hz => ite_eq_right (he z hz) : ∀ z ∈ S,
    (if Covers g w z x then (1:ℝ) else 0) = 0)]

theorem blanket_val (hw : 4*w ≤ n) (S : Finset X) (x : X) :
    0 ≤ blanket g w S x ∧ blanket g w S x ≤ mask g w S x := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,sum_le_sum fun z _ => ?_⟩
  have h := smooth g hw z
  split
  · linarith only [h.unit x,sq_nonneg (residue g w z x)]
  rename_i hn
  rw [(h.out x hn).1]
  norm_num

theorem square_gap {a b r : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (h : (a-b)^2 ≤ r) :
    (a^2-b^2)^2 ≤ 4*r := by
  rw [sq_sub_sq,mul_pow]
  have he : (a+b)^2 ≤ 4 := by linarith only [ha,hb,sq_nonneg (a-b)]
  exact (mul_le_mul he h (sq_nonneg _) (by norm_num))

variable (hw : 4*w ≤ n) (h : Separate g w S)
include hw h
theorem blanket_step (x : X) (i : I) :
    (blanket g w S x-blanket g w S (x+δ i))^2 ≤ 32/(w:ℝ)^2 * mask g w S x ∧
    (blanket g w S x-blanket g w S (x+δ i))^2 ≤ 32/(w:ℝ)^2 * mask g w S (x+δ i) := by
  have he (b : X) (hb : b = x ∨ b = x+δ i) :
      (blanket g w S x-blanket g w S (x+δ i))^2 ≤ 32/(w:ℝ)^2 * mask g w S b := by
    let D (z : X) := (sink g w z x)^2 - (sink g w z (x+δ i))^2
    have hd (z : X) : (D z)^2 ≤ 32/(w:ℝ)^2 * (if Covers g w z b then 1 else 0) := by
      have hs := smooth g hw z
      have hu (y : X) : (sink g w z y)^2 ≤ 1 := by
        linarith only [hs.unit y,sq_nonneg (residue g w z y)]
      have hg : bend (sink g w z) (residue g w z) x (x+δ i) ≤ Cell.charge g w z b := by
        rcases hb with h₀|h₀ <;> rw [h₀]
        · exact (hs.loss x i).1
        exact (hs.loss x i).2
      apply (square_gap (hu _) (hu _) ((le_add_of_nonneg_right (sq_nonneg _)).trans hg)).trans_eq
      unfold Cell.charge Covers
      split <;> ring
    rw [blanket,blanket,← sum_sub_distrib]
    change (∑ z ∈ S, D z)^2 ≤ _
    by_cases hk : ∃ z ∈ S, D z ≠ 0
    · obtain ⟨z,hz,h₀⟩ := hk
      have hn (y : X) (hy : D y ≠ 0) : Covers g w y b := by
        by_contra hh
        have ht := hd y
        rw [ite_eq_right hh,mul_zero] at ht
        exact hy (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
      rw [sum_eq_single_of_mem z hz (fun y hy hy' => by
        by_contra hy₀
        exact hy' (h y hy z hz b (hn _ hy₀) (hn _ h₀)))]
      exact (hd z).trans (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun y => if Covers g w y b then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) hz) (by positivity))
    push Not at hk
    rw [sum_eq_zero hk,show (0:ℝ)^2 = 0 by norm_num]
    exact mul_nonneg (by positivity) (mask_val g h b).1
  exact ⟨he x (.inl rfl),he _ (.inr rfl)⟩

end AH.Swarm
