module

public import Pairing.MoveCurrent
public import Pairing.LoadCurrent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The spatial weight for the far cut on a physical torus -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Panel GibbsTrace

variable {X I : Type} [AddCommGroup X] {δ : I → X} {l : ℕ}
open Wick Wick.Patch Records
variable [Fintype I] (g : Spectral.Grid δ (side l)) (i : I)
def spatial : Flux.Gauge X where
  d x y := (2:ℝ)^separation g x y
  unit _ _ := one_le_pow₀ (by norm_num)
  refl x := by rw [separation_self,pow_zero]
  triangle x y z := by
    have h := length_triangle g (m := 0) (0,x) (0,y) (0,z)
    simp only [length,sub_self,show rad (0:Coord 0) = 0 from by simp [rad],add_zero] at h
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  q := far g i
  save := saving l
  nn := by unfold saving; positivity

local notation "Γ" => spatial g i
variable {ι κ : Type} {r : ι → X} {c : κ → X} {D : Matrix ι κ ℝ}

theorem short_lift (hh : ∀ j k, D j k ≠ 0 → neighbors δ (r j) (c k)) :
    Controls ((Γ).lift r c D) ((2:ℝ) • D.map abs) := by
  apply ((Γ).lift_nn r c D).mono
  intro j k
  change |D j k| * (2:ℝ)^(separation g (r j) (c k)) ≤ 2 * |D j k|
  by_cases h : D j k = 0
  · simp [h]
  have ht := space_lip g (r j) _ _ (hh j k h).flip
  rw [separation_self,zero_add] at ht
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ht).trans_eq (pow_one _)) (abs_nonneg _)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem short_derivative (hd : Simple δ) (z : X)
    (hh : ∀ j k, D j k ≠ 0 → neighbors δ (r j) (c k)) :
    (Γ).Pays c ((Γ).atCut z r c D (currentMatrix δ i r c D))
      ((14*(side l:ℝ)) • D.map abs) z := by
  intro j k
  rw [Flux.Gauge.atCut,Flux.shift_apply,currentMatrix,Matrix.of_apply,
    Function.comp_apply,Function.comp_apply,← sub_mul,abs_mul,mul_right_comm,
    Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  change |flow δ i (r j) (c k) - (far g i z (r j) - far g i z (c k))| * saving l * |D j k| ≤
    _ * (2:ℝ)^separation g (c k) z
  by_cases h : D j k = 0
  · simp [h]
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (space_lip g z _ _ (hh j k h))
  rw [pow_succ,separation_swap g z (c k)] at ht
  exact (mul_le_mul_of_nonneg_right ((cut_error g i z hd (hh j k h)).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) (abs_nonneg _)).trans_eq (by ring)

variable [Fintype X] {N : ℕ} {T : Record X N} {t U μ β : ℝ}
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

theorem nearby {u v : Point X I N} (he : M₀ u v ≠ 0) : neighbors δ u.2 v.2 := by
  by_cases h : u.2 = v.2
  · exact .inl h
  rw [split_spacetime,Matrix.add_apply,Clock.by_site h,zero_add] at he
  exact (near_pulse (L := 0) he).1

theorem part_rate (hd : Simple δ) (z : X) (T : Record X N) (t U μ β : ℝ)
    (r : ι → Point X I N) (c : κ → Point X I N) :
    (Γ).Pays (Prod.snd ∘ c)
      ((Γ).atCut z (Prod.snd ∘ r) (Prod.snd ∘ c) ((spacetime δ t U μ β i T).submatrix r c)
        ((tangent δ i (spacetime δ t U μ β i T)).submatrix r c))
      ((14*(side l:ℝ)) • ((lines δ t U μ β T).submatrix r c).map abs) z := by
  have he := short_derivative g i (D := (lines δ t U μ β T).submatrix r c)
    (r := Prod.snd ∘ r) (c := Prod.snd ∘ c) hd z (fun _ _ h => (near_pulse (L := 0) h).1)
  intro j k
  by_cases h : (r j).2 = (c k).2
  · rw [Flux.Gauge.atCut,Flux.shift_apply,tangent,currentMatrix,
      Matrix.submatrix_apply,Matrix.of_apply]
    simp only [Function.comp_apply,h,flow_self hd,zero_mul,sub_self,abs_zero]
    exact mul_nonneg (by simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]; positivity)
      ((Γ).pos ..)
  specialize he j k
  simp only [Flux.Gauge.atCut,Flux.shift_apply,Function.comp_apply,tangent,currentMatrix,
    Matrix.submatrix_apply,Matrix.of_apply,split_spacetime,Matrix.add_apply,Clock.by_site h,
    zero_add] at he ⊢
  exact he

end AH.Sweep.Beacon
