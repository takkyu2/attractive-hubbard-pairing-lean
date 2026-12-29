module

public import Pairing.RayRings
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One moving level against all levels of a fixed comparison path -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

def level (w : ℕ) (T : ℕ → Cell n) (x : Cell n) := ∑ j ∈ range (w+1), fade (gap x (T j))

def Axial (w : ℕ) (t : ℕ) (T : ℕ → Cell n) (x : Cell n) :=
  ∀ j ≤ w, t ≤ j + gap x (T j) ∧ j ≤ t + gap x (T j)

variable {T : ℕ → Cell n} {X : Ω → Cell n}

theorem slice_bound [Fintype Ω] (hx : Injective X) (ht : ∀ o, Axial w t T (X o)) (r : ℕ) :
    ((univ ×ˢ range (w+1)).filter (fun z : Ω × ℕ => gap (X z.1) (T z.2) ≤ r)).card ≤
      (2*r+1)^5 := by
  let S := (univ ×ˢ range (w+1)).filter (fun z : Ω × ℕ => gap (X z.1) (T z.2) ≤ r)
  have h₁ (z : Ω × ℕ) (hz : z ∈ S) : z.2 ∈ Icc (t-r) (t+r) := by
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    have he := ht z.1 z.2 (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2))
    rw [mem_Icc]
    omega
  have h₂ (j) (_ : j ∈ Icc (t-r) (t+r)) :
      ∑ _z ∈ S.filter (fun z => z.2 = j), (1:ℕ) ≤ (2*r+1)^4 := by
    rw [sum_const,smul_eq_mul,mul_one]
    refine le_trans ?_ (ball_card (T j) r)
    apply card_le_card_of_injOn (fun z => X z.1)
    · intro z hz
      have hh := mem_filter.mp hz
      change X z.1 ∈ ball (T j) r
      rw [inside,reverse,← hh.2]
      exact (mem_filter.mp hh.1).2
    intro z hz y hy he
    exact Prod.ext (hx he) ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)
  have hh := sum_le_sum h₂
  rw [sum_fiberwise_of_maps_to h₁,sum_const,sum_const,Nat.card_Icc] at hh
  simp only [smul_eq_mul,mul_one] at hh
  rw [show 5 = 4+1 by rfl,pow_succ']
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

theorem many_levels [Fintype Ω] (hx : Injective X) (ht : ∀ o, Axial w t T (X o)) :
    ∑ o, level w T (X o) ≤ budget := by
  unfold level
  rw [← sum_product univ (range (w+1)) (fun z => fade (gap (X z.1) (T z.2)))]
  exact shells (fun z : Ω × ℕ => gap (X z.1) (T z.2)) (slice_bound hx ht)

theorem level_bound {x : Cell n} (ht : Axial w t T x) :
    0 ≤ level w T x ∧ level w T x ≤ budget := by
  refine ⟨sum_nonneg (fun _ _ => (fade_pos _).le),?_⟩
  simpa using many_levels (X := fun _ : Unit => x) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => ht)

end AH.Cubic.RayPath
