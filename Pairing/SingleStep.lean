module

public import Pairing.FreeJump
import Mathlib.Tactic.Positivity

/-! # A single shear costs one coefficient, independent of the size of the grid -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock

open GibbsTrace
variable {X : Type} {n : ℕ} {R : Pins n X} {s u : Fin (n+1)}
  {x y : X}

variable {L : SqR (Grid n X)} {b C : ℝ}

theorem single_sum {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (h : ∀ i, f i ≠ 0 → |f i| ≤ b ∧ |g i| ≤ C) : |∑ i, f i * g i| ≤ b*C := by
  by_cases hh : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := hh
    rw [sum_eq_single_of_mem i (mem_univ i) (by
      intro j _ hj
      rw [show f j = 0 from Classical.by_contradiction fun hn => hj (hu j i hn hi),zero_mul]),abs_mul]
    exact mul_le_mul (h i hi).1 (h i hi).2 (abs_nonneg _) hb
  push Not at hh
  simpa only [hh,zero_mul,sum_const_zero,abs_zero] using mul_nonneg hb hc

variable [Fintype X] {G : SqR (Grid n X)} {v : Grid n X}

theorem Timed.first (h : Timed R L) (hb : 0 ≤ b) (hc : 0 ≤ C) (hL : ∀ i j, |L i j| ≤ b)
    (hg : ∀ y, |G (s,y) v| ≤ C) (x : X) : |(L*G) (s,x) v| ≤ b*C := by
  rw [Matrix.mul_apply]
  apply single_sum (fun i j hi hj => (h.single _ _ _ _ hi hj rfl).2) hb hc
  rintro ⟨t,y⟩ hi
  have he : s = t := (h.localTime _ _ hi).1
  rw [he] at hg
  exact ⟨hL ..,hg _⟩

theorem Timed.second (h : Timed R L) (hb : 0 ≤ b) (hc : 0 ≤ C) (hL : ∀ i j, |L i j| ≤ b)
    (hg : ∀ y, |G v (s,y)| ≤ C) (x : X) : |(G*L) v (s,x)| ≤ b*C := by
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (G v _)]
  apply single_sum _ hb hc
  · rintro ⟨t,y⟩ hi
    have he : t = s := (h.localTime _ _ hi).1
    rw [← he] at hg
    exact ⟨hL ..,hg _⟩
  intro i j hi hj
  exact (h.single _ _ _ _ hi hj ((h.localTime _ _ hi).1.trans (h.localTime _ _ hj).1.symm)).1

end AH.Wick.Clock
