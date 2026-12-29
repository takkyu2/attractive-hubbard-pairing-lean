module

public import Pairing.DeepEdge
import Mathlib.Tactic.Positivity

/-! # Screened changes on a microscopic sweep with unchanged clocks -/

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

theorem deep.excludes {ι : Type} {χ : Node X I N → ℝ} {r c : ι → Node X I N}
    (hp : deep δ T r c L k χ) {z i : Node X I N}
    (hi : i ∉ Set.range r ∨ i ∉ Set.range c)
    (he : close δ T L i z) : χ z ≠ 0 := by
  intro hz
  obtain ⟨_,_,hz',hk⟩ := hp.boundary hi he hz
  rw [centered hz'] at hk
  omega

omit [LinearOrder σ] [LinearOrder τ] [Fintype σ] [Fintype τ] in
theorem wall_cover {χ : Node X I N → ℝ}
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hp' : deep δ T' r₂ c₂ L k χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hb : ∀ u, χ u = 0 ∨ χ u = 1) (he : Λ = Λ₂)
    (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) :
    Cover M₁ M₂ r₁ c₁ r₂ c₂ χ := by
  have hrow (u) (hu : u ∉ Set.range r₁) (z) : M₁ u z = M₂ u z :=
    of_not_not fun h => hu (hp.inside _ (hd _ _ h)).1
  refine ⟨hh.row_inj,hh.column_inj,hh'.row_inj,hh'.column_inj,hr,hc,hrow,?_,?_,?_⟩
  · intro z hz u
    by_cases hu : u ∈ Set.range r₁
    · have hu' : u ∈ Set.range r₂ := hr ▸ hu
      have hz' : z ∉ Set.range c₂ := by rw [← hc]; exact hz
      obtain ⟨i,hi⟩ := hu
      obtain ⟨j,hj⟩ := hu'
      have h₁ := hh.left (fun i hi => hz ⟨i,hi⟩) i
      have h₂ := hh'.left (fun j hj => hz' ⟨j,hj⟩) j
      rw [hi] at h₁
      rw [hj] at h₂
      rw [split_spacetime,split_spacetime,Matrix.add_apply,Matrix.add_apply,h₁,h₂,he]
    exact hrow _ hu _
  · intro u hu i hi
    rw [hrow _ hu] at hi
    have hu' : u ∉ Set.range r₂ := by rw [← hr]; exact hu
    exact (hb _).resolve_left (hp'.excludes (.inl hu') (external_row hh' hu' i hi))
  intro z hz i hi
  exact (hb _).resolve_left (hp.excludes (.inr hz) (external_col hh hz i hi).flip)

variable {D : Finset X} {l h : ℕ}
local notation "χ" => mask (n := Depth N (width X I)) D l h

theorem screening (hy : 1 ≤ Y) (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hp' : deep δ T' r₂ c₂ L k χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (he : Λ = Λ₂) (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0)
    (hg : shielded δ t U μ β T A L a) (hg' : shielded δ t U μ β T' A' L a)
    (ha : (pulled Λ A M₁).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hm : (M₁).det ≠ 0) {b : ℝ}
    (hs : reduction Y k * (2 * D.card + charge I t β (spread I T A univ)) ≤ b)
    (hv : 2 * (b * burden M₁ r₁ c₁) ≤ 1) :
    Stable M₁ M₂ r₁ c₁ r₂ c₂ b := by
  have hb (u : Node X I N) : χ u = 0 ∨ χ u = 1 := by unfold mask; split <;> simp
  have hf := wall_cover hh hh' hp hp' hr hc hb he hd
  have hd' := attenuate hy hh hh' hp hp' hc hg hg' hb hd
  have hz : 0 ≤ reduction Y k := by unfold reduction; positivity
  exact hf.stable ha ha' hm hd'
    ((mul_le_mul_of_nonneg_left (wall_cost hh hh' ht hβ hμ hd) hz).trans hs) hv

end AH.Sweep.Panel
