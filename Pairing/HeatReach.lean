module

public import Pairing.HeatCloud
public import Pairing.FundedCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform aggregate bound from just the maximal number of seeds in one cell -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}



open Cell Swarm Supply Filter

variable [Fintype X] {q A : ℝ} {w k : ℕ} [NeZero w] (r : Fin k → X)

def seeds (q : ℝ) (j : Fin k) := cloud g q (r j)

def localCap (w : ℕ) (A : ℝ) := ∀ x, ((univ.filter fun j => Covers g w x (r j)).card : ℝ) ≤ A

local notation "R₀" => ratio I w q
local notation "b₀" => (4*(w:ℝ))^Fintype.card I

omit [Fintype X] in
theorem reach_local (hw : 4*w ≤ L) (hq : 0 < q) {x y : X} (h : Covers g w x y) :
    reach (seeds g r q) y ≤ R₀ * reach (seeds g r q) x := by
  rw [reach,reach,Finset.mul_sum]
  exact sum_le_sum fun _ _ => cloud_local g hw h hq _

theorem reach_bound (hw : 4*w ≤ L) (hq : 0 < q) (h : q ≤ 1)
    (ha : 0 ≤ A) (hc : localCap g r w A) (z : X) :
    reach (seeds g r q) z ≤ R₀*A/b₀ := by
  have ht := NeZero.pos w
  have hd : 0 ≤ R₀ := (Real.exp_pos _).le
  rw [le_div_iff₀ (by positivity),reach,Finset.sum_mul]
  have he (j : Fin k) :
      seeds g r q j z*b₀ ≤ ∑ x, if Covers g w x (r j) then R₀*cloud g q z x else 0 := by
    rw [← sum_filter, mul_comm]
    have hb : b₀ = ((univ.filter fun x => Covers g w x (r j)).card : ℝ) := by
      rw [cover_card g hw]; push_cast; rfl
    rw [hb,← nsmul_eq_mul,← sum_const,seeds,cloud_swap]
    exact sum_le_sum fun _ hx => cloud_local g hw (mem_filter.mp hx).2 hq _
  apply (sum_le_sum fun j _ => he j).trans
  rw [sum_comm]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (cloud_total g hq h z) (mul_nonneg hd ha)).trans_eq
    (mul_one _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc x)
    (mul_nonneg hd (cloud_pos g hq z x).le)).trans_eq (by ring)

variable {U μ β ρ r₀ ε θ : ℝ}

theorem fund_seeds (i : I) (hw : 4*w ≤ L) (hq : 0 < q) (h : q ≤ 1)
    (ha : 0 ≤ A) (hc : localCap g r w A)
    (ht : θ ∈ Set.Icc (0:ℝ) (1/4)) (hU : 0 ≤ U) (hβ : 0 ≤ β)
    (hl : Estimate g w ρ t U μ β)
    (hr : 0 < r₀) (he : 10^11*R₀*ρ ≤ r₀)
    (h₁ : 2^Fintype.card I * (2*R₀*(R₀*A/b₀)) ≤ r₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, fundedLaw δ t U μ β i (seeds g r q) r₀ ε θ n := by
  have hd : 0 ≤ R₀ := (Real.exp_pos _).le
  refine paid_slots i ht hU hβ hl hd hr he (fun _ _ => (cloud_pos g hq _ _).le)
    (fun _ => cloud_total g hq h _) ?_ (fun _ _ => reach_local g r hw hq) hε
  intro z
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (reach_bound g r hw hq h ha hc z) (by positivity)) (by positivity)).trans h₁

end AH.Census.Group.Heat
