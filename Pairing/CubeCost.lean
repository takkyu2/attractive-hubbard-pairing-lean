module

public import Pairing.CubeCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The two-route cost with arbitrary dependence on the environment -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

def stake (d : ℕ) (δ : ℝ) := ((4:ℝ) * Real.exp (3*δ))^d

theorem stake_ge (d : ℕ) (hδ : 0 ≤ δ) : 1 ≤ stake d δ :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp_iff.mpr (by positivity)))

omit [Fintype E] in
theorem Screen.cost (h : Screen M L W U) (hm : Slope M) (hl : Slope L)
    (hd : degree u d) (hδ : 0 ≤ δ) :
    collision M L δ W ≤ stake d δ ^ (shared U ∅ (projected M) (projected L)).card *
      Real.exp (3*δ*d*closeSum (projected M) (projected L)) := by
  obtain ⟨hk,hb⟩ := h.size hm hl hd
  have he : 1 ≤ Real.exp (3*δ) := Real.one_le_exp_iff.mpr (by positivity)
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    (pow_le_pow_right₀ he hb) (by positivity) (by positivity)).trans ?_
  rw [Nat.mul_add,pow_add,← mul_assoc,← mul_pow,pow_mul,stake]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (stake_ge _ hδ)) _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_left (common_cost (projected M) (projected L))
    (show (0:ℝ) ≤ 3*δ*d by positivity)
  linarith

variable {F G : Ω → Map n u v a b} {Z : Ω → Finset E}

omit [Fintype E] in
theorem Sparse.collision_le (h : Sparse μ X c q) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : choices*(stake d δ*q) ≤ ε/4)
    (hd : degree u d) (hδ : 0 ≤ δ)
    (hf : ∀ o, Slope (F o)) (hg : ∀ o, Slope (G o))
    (hh : ∀ o, Screen (F o) (G o) (Z o) (X o))
    (hb : ∀ o, projected (F o) = B) (ht : ∀ o, projected (G o) = C) :
    μ (fun o => collision (F o) (G o) δ (Z o)) ≤
      c * Real.exp ((2*ε+3*δ*d)*closeSum B C) := by
  have h₁ (o) := (hh o).cost (hf o) (hg o) hd hδ
  simp only [hb,ht] at h₁
  apply (μ.mono h₁).trans
  rw [μ.scale_right,add_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.common hc hq (stake_ge _ hδ) he he' hs B C)
    (Real.exp_pos _).le

end AH.Cubic
