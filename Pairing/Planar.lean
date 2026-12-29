module

public import Pairing.Tilt
public import Pairing.Reflection
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A finite-volume Koma–Tasaki upper bound on every square torus

The same exponent works for every chemical potential and attraction.
The limit here is taken at fixed positive temperature.
-/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
namespace AH
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]

def moveOrigin (x : X) : Arc X I ≃ Arc X I :=
  ((Equiv.subRight x).prodCongr (Equiv.refl I)).prodCongr (Equiv.refl Bool)

omit [Fintype X] [Fintype I] in
theorem grad_origin (δ : I → X) (v : X → ℝ) (x : X) (a : Arc X I) :
    grad δ (fun z => v (z-x)) a = grad δ v (moveOrigin x a) := by
  rcases a with ⟨⟨z,i⟩,b⟩
  change _ = grad δ v ((z-x,i),b)
  cases b <;> simp [grad,src,dst,add_sub_right_comm]

theorem energy_origin (δ : I → X) (v : X → ℝ) (x : X) :
    Dirichlet δ (fun z => v (z-x)) = Dirichlet δ v := by
  simp only [Dirichlet, grad_origin]
  exact Equiv.sum_comp (moveOrigin x) (fun a => grad δ v a ^ 2)

namespace Planar
variable {n : ℕ} {t U μ β : ℝ}

def exponent (t β : ℝ) : ℝ := 1/(32*(1+β*t))

theorem exponent_pos (ht : 0 ≤ t) (hβ : 0 ≤ β) : 0 < exponent t β := by
  unfold exponent
  positivity

theorem power_upper (ht : 0 ≤ t) (hβ : 0 ≤ β) (x y : Plane n) :
    G (square n) t U μ β x y ≤ (1 + (R (y-x) : ℝ)) ^ (-exponent t β) := by
  let u := 2 * exponent t β
  let d := R (y-x)
  have he := exponent_pos ht hβ
  have hu : 0 ≤ u := by unfold u; positivity
  have hc : 16 * (β*t) * u ≤ 1 := by
    unfold u exponent
    field_simp
    linarith
  have hu₁ : u ≤ 1 := by
    unfold u exponent
    field_simp
    nlinarith
  have hv : ∀ a, |grad (square n) (fun z => shellField d u (z-x)) a| ≤ 1 := by
    intro a
    rw [grad_origin]
    exact shell_bound _ hu hu₁ _
  refine (gauge_upper _ _ _ _ _ _ ht hβ hv x y).trans ?_
  rw [energy_origin, sub_self, Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have eh : shellField d u (0 : Plane n) - shellField d u (y-x) = -(u * harmonicSum d) := by
    rw [← shell_height, neg_sub]
  have es : Dirichlet (square n) (shellField d u) ≤ 8 * u ^ 2 * harmonicSum d :=
    shell_energy n d u
  rw [eh]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left es (show (0:ℝ) ≤ 2 by norm_num))
    (mul_nonneg hβ ht)
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg hu (harmonic_nonneg d))
  have h₃ := mul_le_mul_of_nonneg_left (harmonic_log d) he.le
  change _ ≤ Real.log (1 + (d:ℝ)) * (-exponent t β)
  unfold u at *
  linarith only [h₁,h₂,h₃]

theorem power_sum (n k : ℕ) (ht : 0 ≤ t) (hβ : 0 ≤ β) (x : Plane n) :
    ∑ y, G (square n) t U μ β x y ≤
      (2*(k:ℝ)+1)^2 + (side n:ℝ)^2 * (1 + (k:ℝ)) ^ (-exponent t β) := by
  let m := (1 + (k:ℝ)) ^ (-exponent t β)
  let W (z : Plane n) := (if z ∈ ball n k then (1:ℝ) else 0) + m
  have hm : 0 ≤ m := Real.rpow_nonneg (by positivity) _
  have h (y : Plane n) : G (square n) t U μ β x y ≤ W (y-x) := by
    apply (power_upper ht hβ x y).trans
    unfold W
    split
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr
        (exponent_pos ht hβ).le)).trans (le_add_of_nonneg_right hm)
    · rename_i e
      have hk : k ≤ R (y-x) := by
        simp [ball] at e
        exact e.le
      rw [zero_add]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
        (neg_nonpos.mpr (exponent_pos ht hβ).le)
  refine (sum_le_sum (fun y _ => h y)).trans ?_
  change ∑ y, W ((Equiv.subRight x) y) ≤ _
  rw [Equiv.sum_comp]
  simp only [W, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one, card_univ, card_site, Nat.cast_pow]
  exact add_le_add_left (by exact_mod_cast ball_card n k) _

theorem uniform_upper (n k : ℕ) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    uniform (square n) t U μ β ≤
      (2*(k:ℝ)+1)^2 / (side n:ℝ)^2 + (1 + (k:ℝ)) ^ (-exponent t β) := by
  have hn : 0 < (side n : ℝ) := by unfold side; positivity
  rw [uniform,card_site,Nat.cast_pow,div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun x _ => power_sum (μ := μ) (U := U) n k ht hβ x)).trans ?_
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

theorem no_order (ht : 0 ≤ t) (hU : 0 ≤ U) (hβ : 0 ≤ β) :
    Tendsto (fun n => uniform (square n) t U μ β) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le ?_, ?_⟩
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      G_nonneg _ _ _ _ _ hU hβ _ _) (sq_nonneg _)
  intro a ha
  have htop : Tendsto (fun k : ℕ => 1 + (k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := (tendsto_rpow_neg_atTop (exponent_pos ht hβ)).comp htop
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (half_pos ha))).exists
  have hs : Tendsto (fun n => (side n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hn := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hs).const_div_atTop
    ((2 * (k : ℝ) + 1)^2)
  filter_upwards [hn.eventually (gt_mem_nhds (half_pos ha))] with n h
  exact (uniform_upper n k ht hβ).trans_lt ((add_lt_add h hk).trans_eq (add_halves _))

end Planar
end AH
