module

public import Pairing.RayFold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allowing a bounded number of vertical edges at each level -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

def Tube (w : ℕ) (X : ℕ → Cell n) (B : Finset (Cell n)) :=
  ∀ x ∈ B, ∃ j ≤ w, gap x (X j) ≤ 3

variable {X T : ℕ → Cell n} {B C : Finset (Cell n)} {x y z : Cell n}

theorem near_cost (h : gap x y ≤ 3) (z : Cell n) :
    fade (gap x z) ≤ 2 * fade (gap y z) := by
  have h₁ : gap y z / 32 ≤ gap x z / 32 + 1 := by
    have := triangle y x z
    rw [reverse y x] at this
    omega
  have he : (1/2:ℝ)^(gap x z/32 + 1) ≤ (1/2:ℝ)^(gap y z/32) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h₁
  unfold fade
  rw [pow_succ] at he
  linarith

theorem Tube.sum (h : Tube w X B) (F : Cell n → ℝ) (hp : ∀ x, 0 ≤ F x)
    (hg : ∀ x y, gap x y ≤ 3 → F x ≤ 2*F y) :
    ∑ x ∈ B, F x ≤ 4802 * ∑ j ∈ range (w+1), F (X j) := by
  let c := fun x j => if gap x (X j) ≤ 3 then F x else 0
  have hs (x) (hx : x ∈ B) : F x ≤ ∑ j ∈ range (w+1), c x j := by
    obtain ⟨j,hj,he⟩ := h _ hx
    have h₁ : ∀ k ∈ range (w+1), 0 ≤ c x k := by
      intro k _; unfold c; split; exact hp _; exact le_rfl
    refine le_trans ?_ (single_le_sum h₁ (mem_range.mpr (Nat.lt_succ_of_le hj)))
    simp [c,he]
  apply (sum_le_sum hs).trans
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold c
  rw [← sum_filter]
  let A := B.filter (fun x => gap x (X j) ≤ 3)
  have hc : A.card ≤ 7^4 := by
    refine le_trans ?_ (ball_card (X j) 3)
    exact card_le_card fun x hx => inside.mpr ((reverse _ _).trans_le (mem_filter.mp hx).2)
  refine (sum_le_sum (g := fun _ => 2*F (X j))
    (fun x hx => hg _ _ (mem_filter.mp hx).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc' : (A.card:ℝ) ≤ 7^4 := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (mul_nonneg (by norm_num) (hp _))).trans_eq ?_
  ring

theorem Tube.close (h : Tube w X B) (g : Tube w T C) :
    closeSum B C ≤ 4802^2 * ∑ j ∈ range (w+1), level w T (X j) := by
  have h₁ (x y : Cell n) (he : gap x y ≤ 3) : nearby x C ≤ 2*nearby y C := by
    unfold nearby
    rw [mul_sum]
    exact sum_le_sum fun z _ => near_cost he z
  refine (h.sum (fun x => nearby x C) (fun x => nearby_nn x C) h₁).trans ?_
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j _ => g.sum (fun z => fade (gap (X j) z)) (fun _ => (fade_pos _).le) ?_
  intro x y he
  rw [reverse (X j) x,reverse (X j) y]
  exact near_cost he _

end AH.Cubic.RayPath
