module

public import Pairing.GroupedLinks
public import Pairing.ExtendedScreen
public import Pairing.LinkedDirect
public import Pairing.LeadingLinks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A full determinant estimate for any number of forced rows in a protected region -/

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


open Census
variable {D : Finset X} {l h : ℕ} {κ : Type} [Fintype κ]
  {u v : κ → Node X I N} {z : κ → τ}
local notation "χ" => mask (n := Depth N (width X I)) D l h
local notation "d₀" => Fintype.card I

theorem masked_links {α : Type} {M : SqR α} {x y : κ → α} {f : α → ℝ}
    (hx : ∀ i, f (x i) = 0) (hy : ∀ i, f (y i) = 0) (s : ℝ) :
    masked f M (raisedLinks M x y s) := by
  intro i j hn
  obtain ⟨a',rfl,rfl⟩ := links_only hn
  exact ⟨hx a',hy a'⟩

set_option maxHeartbeats 800000 in
theorem forced_comparison {n K M w : ℕ} {ν H b : ℝ} {S : Finset (Coord n)}
    (hN : N = side n) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L w)
    (hd' : Simple δ) (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (hp' : deep δ T' r₂ c₂ L k χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (he : Λ = Λ₂) (hj : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0)
    (h₁ : shielded δ t U μ β T A L a)
    (ha : (pulled Λ A M₁).det ≠ 0) (hm : (M₁).det ≠ 0)
    (hi : isolated δ T' A') (hw : (spread I T' A' univ).card ≤ M*S.card)
    (hS : duration S (β*scale t U) ≤ H)
    (hl : ∀ s, (foot I T' (A' s)).card ≤ 4*L)
    (hq : (univ.filter fun i => (pieces Λ₂ A' i).charged).card ≤ K)
    (hx : ∀ i, χ (u i) = 0) (hy : ∀ i, χ (v i) = 0) (gs : Vacancies A' Λ₂ z u v)
    (gq : ∀ i ∉ Set.range z, Piece.regular (Y^51) (pieces Λ₂ A' i))
    (hs : reduction Y k * (2 * D.card + charge I t β (spread I T A univ)) ≤ b)
    (hv' : 2 * (b * burden M₁ r₁ c₁) ≤ 1) :
    (force M₂ u v).det ≠ 0 ∧
    |Real.log (force M₂ u v).det - ((∑ i ∈ univ.filter (fun j => j ∉ Set.range z),
      Real.log (pieces Λ₂ A' i).volume) + mainCost δ t U μ β T' A' + exteriorLog M₁ r₁ c₁)| ≤
      accuracy d₀ K M H Y + M * H * degree d₀ * (dt N * (β*U/2)) + 2 * (b * burden M₁ r₁ c₁) := by
  refine forced_ratio (r' := r₂) (c' := c₂) hm ha (gs.rows hh') ?_
  intro s hs₁
  have hreg := gs.regular hh' hs₁ (one_le_pow₀ hg.wide) gq
  have hh₀ : backbone ℛ₂ + raisedLinks Λ₂ u v s = raisedLinks M₂ u v s := by
    rw [split_spacetime,links_add]
  obtain ⟨hr₀,_,_,hμ'⟩ := small_parameters ht hU (dilate_spec ht hU) hn hv hd
  rw [← hμ] at hμ'
  have h₂ := damped (gs.primary s) (masked_links hx hy s) hp' hh' hd' hi ht hU hβ
    hn hv hμ hd hg hl hreg
  obtain ⟨h₃,h₄⟩ := linked_direct (gs.primary s) hN hh' hd' hi ht hU hβ hn hv hμ hd hw hS hg hl hq hreg
  rw [hh₀] at h₂ h₃ h₄
  refine ⟨extended_screen (masked_links hx hy s) hg.wide ht hβ
    ((le_mul_of_one_le_right (abs_nonneg _) hr₀).trans hμ') hh hh' hp hp' hr hc he hj h₁ h₂
    ha h₃ hm hs hv',h₃,?_⟩
  rw [gs.opened_log hh' hs₁,← sub_add_eq_sub_sub,add_assoc ((Fintype.card κ : ℝ) * Real.log s)] at h₄
  unfold pulled at h₄
  convert h₄ using 1
  congr 7

end AH.Sweep.Panel
