module

public import Pairing.HiddenEdit
public import Pairing.Damped
import Mathlib.Tactic.Positivity

/-! # Full determinant comparison with an additional source in the second record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Wick.Patch GibbsTrace

variable {τ : Type} [LinearOrder τ] [Fintype σ] [Fintype τ] {T' : Record X N}
  {A' : τ → Placed (Depth N (width X I)) X} {a : I}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "M₁" => spacetime δ t U μ β a T
local notation "M₂" => spacetime δ t U μ β a T'
local notation "r₁" => origin Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₁" => position Λ A
local notation "c₂" => position Λ₂ A'

open Census.Group
local notation "Y" => dilate t U

variable {L k : ℕ}


variable {Z : SqR (Node X I N)}

theorem attenuate_edit {χ : Node X I N → ℝ} (hy : 1 ≤ Y)
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hm : masked χ M₂ Z)
    (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L a) (hg' : Damped δ t U μ β T' A' Z L k χ)
    (hb : ∀ u, χ u = 0 ∨ χ u = 1)
    (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) :
    Attenuated M₁ Z r₁ c₁ r₂ c₂ χ (reduction Y k) := by
  intro i hi j hj x y u v hx hx' he
  rw [hidden_wall hm] at he
  have h₀ : χ (r₁ u) = 0 ∨ χ (c₂ v) = 0 := by
    by_contra! hn
    have hz : M₁ (r₁ u) (c₂ v) = M₂ (r₁ u) (c₂ v) := by
      by_contra ne
      exact hn.1 (hd _ _ ne)
    exact he (by rw [wall,Matrix.of_apply,(hb _).resolve_left hn.1,
      (hb _).resolve_left hn.2,one_mul,mul_one,hz,sub_self])
  rw [reduction,le_div_iff₀ (by positivity),sq (2*Y^163)]
  rcases h₀ with h₀|h₀
  · obtain ⟨f,hf,hz,hk⟩ := hp.boundary (.inl hi) (external_row hh hi x hx) h₀
    rw [mul_right_comm]
    exact mul_le_mul (hg.at_distance hy x u f hf hz hk) (hg'.1 v y)
      (abs_nonneg _) (by positivity)
  have hj' : j ∉ Set.range c₂ := by rw [← hc]; exact hj
  have hx'' : M₂ (r₂ y) j ≠ 0 := by
    intro hz
    exact hj (hp.inside _ (hm _ _ (fun he => hx' (he.trans hz))).2).2
  rw [mul_assoc]
  exact mul_le_mul (hg.uniform hy x u) (hg'.2 v y h₀ j hj' (external_col hh' hj' y hx'').flip)
    (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)

variable {D : Finset X} {l h : ℕ}
local notation "χ" => mask (n := Depth N (width X I)) D l h

theorem extended_screen (hm' : masked χ M₂ Z) (hy : 1 ≤ Y) (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hp' : deep δ T' r₂ c₂ L k χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (he : Λ = Λ₂) (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0)
    (hg : shielded δ t U μ β T A L a) (hg' : Damped δ t U μ β T' A' Z L k χ)
    (ha : (pulled Λ A M₁).det ≠ 0) (ha' : (pulled Λ₂ A' Z).det ≠ 0)
    (hm : (M₁).det ≠ 0) {b : ℝ}
    (hs : reduction Y k * (2 * D.card + charge I t β (spread I T A univ)) ≤ b)
    (hv : 2 * (b * burden M₁ r₁ c₁) ≤ 1) :
    Stable M₁ Z r₁ c₁ r₂ c₂ b := by
  have hb (u : Node X I N) : χ u = 0 ∨ χ u = 1 := by unfold mask; split <;> simp
  have hf := wall_cover hh hh' hp hp' hr hc hb he hd
  have hd' := attenuate_edit hy hh hh' hp hm' hc hg hg' hb hd
  have hz : 0 ≤ reduction Y k := by unfold reduction; positivity
  refine (covered_edit hf hp hm').stable ha ha' hm hd' ?_ hv
  rw [hidden_wall hm']
  exact ((mul_le_mul_of_nonneg_left (wall_cost hh hh' ht hβ hμ hd) hz).trans hs)

end AH.Sweep.Panel
