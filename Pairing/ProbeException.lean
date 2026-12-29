module

public import Pairing.Penalty
public import Pairing.ProbeCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous time and activity criteria for regularity -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J C B : Type} [Fintype J] [Fintype B] (F : J → C) (c : C)
  {n : ℕ} (S A : Finset (Coord n)) (D : B → Finset (Coord n))
  (z : State J n) {a g r : ℝ}

def fails (a r : ℝ) :=
  r ≤ Real.exp (area F c S a z) ∨ r ≤ 2^(changes F c S z).card ∨
  (∃ i ∈ changes F c S z, stray F c z i ∨ i ∈ A) ∨
  (∃ b, 4 ≤ (changes F c S z ∩ D b).card)

theorem failure_score (ha : 0 ≤ a) (hr : 4 ≤ r) (hg : r ≤ g) (hb : (Fintype.card B:ℝ) ≤ r)
    (h : fails F c S A D z a r) : r * Fintype.card B ≤
    ∑ b, portion F c S a g z (peak A (D b) r) := by
  have hk (b : B) (i : Coord n) : 1 ≤ peak A (D b) r i := le_trans (by norm_num) (peak_lb _ _ hr i)
  have h₁ : 1 ≤ g := by linarith
  have hu (b) := area_le F c S z (a := a) h₁ (hk b)
  by_cases ht : ∃ b, 4 ≤ (changes F c S z ∩ D b).card
  · obtain ⟨b,hb'⟩ := ht
    apply le_trans _ (single_le_sum (s := univ)
      (fun d _ => (Real.exp_pos _).le.trans (hu d)) (mem_univ b))
    have he : r * Fintype.card B ≤ (Real.sqrt r)^4 := by
      rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by linarith),sq]
      exact mul_le_mul_of_nonneg_left hb (by linarith)
    apply le_trans (he.trans (pow_le_pow_right₀ (by linarith [(sqrt_bounds hr).1]) hb'))
    refine certificate F c S z ha h₁ (hk b) _ inter_subset_left (Real.sqrt_nonneg r) ?_
    exact fun i hi => ⟨fun _ => (sqrt_bounds hr).2.trans hg,
      fun _ => peak_hit A _ hr (mem_inter.mp hi).2⟩
  rw [mul_comm,← nsmul_eq_mul,← card_univ (α := B),← sum_const]
  apply sum_le_sum
  intro b _
  rcases h with h|h|⟨i,hi,h⟩|h
  · exact h.trans (hu b)
  · exact h.trans (certificate F c S z ha h₁ (hk b) _ (Subset.refl _) (by norm_num)
      (fun i _ => ⟨fun _ => by linarith,fun _ => peak_lb _ _ hr i⟩))
  · have he := certificate F c S z ha h₁ (hk b) {i} (singleton_subset_iff.mpr hi) (show 0 ≤ r by linarith)
    simp only [card_singleton,pow_one] at he
    apply he
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨fun _ => hg,fun hs => by rw [peak,ite_eq_left (h.resolve_left hs)]⟩
  exact (ht h).elim

end AH.Census.Group
