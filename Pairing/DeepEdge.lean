module

public import Pairing.Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Crossing a buffer on either side of a change -/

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

variable {χ : Node X I N → ℝ} {L k : ℕ}

theorem deep.boundary {ι : Type} {r c : ι → Node X I N} (hp : deep δ T r c L k χ)
    {i u z : Node X I N} (hi : i ∉ Set.range r ∨ i ∉ Set.range c)
    (he : close δ T L i u) (hz : χ z = 0) :
    ∃ f : X → ℕ, (∀ x y, neighbors δ x y → f x ≤ f y+1) ∧
      f z.2 = 0 ∧ k+1 ≤ radius I T L f z u := by
  obtain ⟨f,hf,hz',hv⟩ := hp z hz
  refine ⟨f,hf,hz',?_⟩
  by_contra! hh
  have hk := hv i ((he.radius_le hf z).trans (Nat.succ_le_succ (Nat.le_of_lt_succ hh)))
  exact hi.elim (fun h => h hk.1) (fun h => h hk.2)

theorem deep.inside {ι : Type} {r c : ι → Node X I N} (hp : deep δ T r c L k χ)
    (z : Node X I N) (hz : χ z = 0) : z ∈ Set.range r ∧ z ∈ Set.range c := by
  obtain ⟨_,_,hz',hv⟩ := hp z hz
  exact hv z (by rw [centered hz']; exact Nat.zero_le _)

def reduction (y : ℝ) (k : ℕ) := (2*y^163)^2 / (y^10)^(k+1)

theorem attenuate (hy : 1 ≤ Y)
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hp' : deep δ T' r₂ c₂ L k χ)
    (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L a) (hg' : shielded δ t U μ β T' A' L a)
    (hb : ∀ u, χ u = 0 ∨ χ u = 1)
    (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) :
    Attenuated M₁ M₂ r₁ c₁ r₂ c₂ χ (reduction Y k) := by
  intro i hi j hj x y u v hx hx' he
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
    exact mul_le_mul (hg.at_distance hy x u f hf hz hk) (hg'.uniform hy v y)
      (abs_nonneg _) (by positivity)
  have hj' : j ∉ Set.range c₂ := by rw [← hc]; exact hj
  obtain ⟨f,hf,hz,hk⟩ := hp'.boundary (.inr hj') (external_col hh' hj' y hx').flip h₀
  obtain ⟨g,hl,hl',he'⟩ := swap_radius (u := r₂ y) (L := L) (T := T') hf hz
  rw [mul_assoc]
  exact mul_le_mul (hg.uniform hy x u) (hg'.at_distance hy v y g hl hl' (hk.trans_eq he'))
    (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)

end AH.Sweep.Panel
