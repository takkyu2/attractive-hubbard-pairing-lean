module

public import Pairing.Blanket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Mildness of the real hopping and chemical potential deformations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Cell

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n) {S : Finset X}
  {α θ ν : ℝ}
local notation "d" => Fintype.card I
local notation "F" => blanket g w S

def ratio (δ : I → X) (p : X → ℝ) (e : Arc X I) := Real.cosh (grad δ p e)
def onsite (dim : ℕ) (ν θ : ℝ) (v : X → ℝ) (x : X) := (4*dim-ν)/2 - θ*v x

variable (hn : 4*w ≤ n) (h : Separate g w S)
include hn h
theorem slope (hα : |α| ≤ 64) (e : Arc X I) :
    (grad δ (α • F) e)^2 ≤ 200000/(w:ℝ)^2 * mask g w S (dst δ e) := by
  have he : (F (dst δ e)-F (src δ e))^2 ≤ 32/(w:ℝ)^2 * mask g w S (dst δ e) := by
    rcases e with ⟨⟨x,i⟩,b⟩
    cases b
    · simp only [src,dst,ite_false,Bool.false_eq_true]
      rw [← neg_sub,even_two.neg_pow]
      exact (blanket_step g hn h x i).2
    exact (blanket_step g hn h x i).1
  have hm := (mask_val g h (dst δ e)).1
  rw [grad,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hα 2
  rw [sq_abs] at hh
  apply (mul_le_mul hh he (sq_nonneg _) (by norm_num)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hm
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

variable (hv : ν ≤ 1) (hw : 10^50 ≤ ν*(w:ℝ)^2)
include hv hw
theorem ratio_bounds (hα : |α| ≤ 64) (e : Arc X I) :
    1 ≤ ratio δ (α • F) e ∧
    ratio δ (α • F) e - 1 ≤ 200000/(w:ℝ)^2 * mask g w S (dst δ e) ∧
    ratio δ (α • F) e ≤ 1+ν/1000 := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have hh := (mul_le_of_le_one_right (by positivity : 0 ≤ 200000/(w:ℝ)^2)
    (mask_val g h (dst δ e)).2).trans (show 200000/(w:ℝ)^2 ≤ ν/1000 by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hw])
  have hg := slope g hn h hα e
  have he : |grad δ (α • F) e| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (hg.trans hh).trans (by linarith only [hv])
  have hy := (Planar.cosh_loss he).trans hg
  exact ⟨Real.one_le_cosh _,hy,by unfold ratio; linarith only [hy,hh]⟩

theorem mild (hd : d = 2 ∨ d = 3) (hν : 0 < ν)
    (ht : ν/1024 ≤ θ) (ht' : θ ≤ ν/512) (hα : |α| ≤ 64)
    {γ : ℝ} (hγ : |γ| ≤ 64) :
    Split.Mild ν (ratio δ (γ • F)) (onsite d ν θ (α • F)) := by
  have he (x : X) : |θ*((α • F) x)| ≤ ν/8 := by
    have hh := (blanket_val g hn S x).2.trans (mask_val g h x).2
    have hp := (blanket_val g hn S x).1
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos
      (show 0 < θ by linarith only [ht,hν])]
    apply (mul_le_mul ht' (mul_le_mul hα hh hp (by norm_num))
      (by positivity) (by positivity)).trans_eq
    ring
  have hlo (x : X) : 4*d-2*ν ≤ 2*onsite d ν θ (α • F) x := by
    unfold onsite; linarith only [(abs_le.mp (he x)).2,hν]
  have hhi (x : X) : 2*onsite d ν θ (α • F) x ≤ 4*d-ν/2 := by
    unfold onsite; linarith only [(abs_le.mp (he x)).1,hν]
  have hr := ratio_bounds g hn h hv hw hγ
  refine ⟨⟨fun e => by rw [ratio,ratio,grad_rev,Real.cosh_neg],?_,?_,?_⟩,?_,?_,hlo,hhi⟩
  · intro e
    rw [abs_of_nonneg (zero_le_one.trans (hr e).1)]
    linarith only [(hr e).2.2,hv]
  · intro x
    have hh : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith only [hlo x,hh,hv]
  · intro x
    have hh : (d:ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
    linarith only [hhi x,hh,hν]
  · intro e
    exact one_le_pow₀ (hr (e,false)).1
  intro e
  rw [Split.rate,edgeWeight]
  apply (pow_le_pow_left₀ (zero_le_one.trans (hr (e,false)).1) (hr (e,false)).2.2 2).trans
  nlinarith only [hν,hv]

end AH.Swarm
