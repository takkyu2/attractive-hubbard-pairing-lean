module

public import Pairing.StrongMotion
public import Pairing.DyadicWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical radius costs for cubic currents at square-root logarithmic distances -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Veil

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}

theorem sqrt_above (hm : c^2 ≤ (m:ℝ)) : c ≤ Real.sqrt (m:ℝ) :=
  (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hm)

def PhysicalWindow (m : ℕ) (b c p : ℝ) (j : ℕ) :=
  ∀ r : ℕ, (r:ℝ)+1 ≤ c*Real.sqrt (m:ℝ) → b*(m:ℝ)^j*Real.exp (-(m:ℝ)) ≤ p^(r+1)

theorem physical_window (hp : 0 < p) (b c : ℝ) (j : ℕ) :
    ∀ᶠ m in atTop, PhysicalWindow m b c p j := by
  filter_upwards [nat_event ((1+c*|Real.log p|)^2),fourth_event b j,nat_event 1]
    with m hm he hm'
  intro r hr
  have hq := mul_le_mul_of_nonneg_left (sqrt_above hm) (Real.sqrt_nonneg (m:ℝ))
  have hs := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hf : fourth m ≤ Real.sqrt (m:ℝ) :=
    (le_self_pow₀ (fourth_large hm') (by decide : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_log hp,← Real.exp_nat_mul,
    Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log p))
    (by positivity : 0 ≤ (r:ℝ)+1)
  have h₂ := mul_le_mul_of_nonneg_right hr (abs_nonneg (Real.log p))
  linarith only [h₁,h₂,hq,hs,hf]

theorem PhysicalWindow.rare {C Ω : Type} [Fintype C] {μ : QXY.Ray.Mean Ω}
    {d : C → C → ℕ} {P : Ω → C → Prop} (h : PhysicalWindow m b c p j)
    (hr : (r:ℝ)+1 ≤ c*Real.sqrt (m:ℝ)) (hp : 0 ≤ p) (ha : 0 ≤ a) (hc : a ≤ b*(m:ℝ)^j*Real.exp (-(m:ℝ)))
    (ht : UniformTest μ d r P a) : Rare μ d (fun o => univ.filter (P o)) p :=
  ht.rare ha hp (hc.trans (h _ hr))

end AH.Census.Group.Heat.Motion
