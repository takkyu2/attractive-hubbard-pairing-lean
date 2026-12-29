module

public import Pairing.SeasonLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common exclusion set for the two endpoint cells and the two prescribed pins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

local notation "𝘭₀" => (m:ℝ)
local notation "𝘭₁" => (loadScale I m σ)
local notation "𝘭₂" => (occupancyCap I K₃ ν)
local notation "𝘭₃" => (physicalFactor K₃)
local notation "𝘭₄" => (bulk 1 (r+1))
local notation "𝘭₅" => (64*𝘭₃/v)
local notation "𝘭₆" => (2*𝘭₄*𝘭₅+2 ≤ 𝘭₀)
local notation "𝘭₇" => (𝘭₄*𝘭₀^2*𝘭₂)
local notation "𝘭₈" => (𝘭₀^4*𝘭₁)

variable {X J J' : Type} {S S' : Finset X} {z : J → X} {z' : J' → X}
    {p₉ : Bool → X} {D₈ : ℝ}

theorem Season.exclusion (h : 𝕋₅) (hn : 𝘭₆)
    (hs : (S.card:ℝ) ≤ 𝘭₇) (hs' : (S'.card:ℝ) ≤ 𝘭₇)
    (hz : ∀ j, z j ∈ S) (hz' : ∀ j, z' j ∈ S') (p₉ : Bool → X) :
    ∃ U : Finset X, (U.card:ℝ) ≤ 𝘭₈ ∧ (∀ j, z j ∈ U) ∧ (∀ j, z' j ∈ U) ∧ ∀ a, p₉ a ∈ U := by
  refine ⟨(S ∪ S') ∪ univ.image p₉,?_,fun j => mem_union_left _ (mem_union_left _ (hz j)),
    fun j => mem_union_left _ (mem_union_right _ (hz' j)),
    fun _ => mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩
  refine le_trans (Nat.cast_le.mpr ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))) ?_
  rw [card_univ,Fintype.card_bool]
  push_cast
  linarith only [(h.both_load hn).1,hs,hs']

theorem Season.short_gap (h : 𝕋₅) (hb : Broad I m σ D₈) :
    gapRadius I m σ ≤ 4*w := by
  have hm := h.coupled.large
  have ht := hb.gap (by have := h.plan.dim; omega)
  have hv := hb.radius
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm 6)
    (show 0 ≤ 𝘭₀^2*runway I m σ by have := hb.pos; positivity)
  have hx : (gapRadius I m σ:ℝ) ≤ (4*w:ℕ) := by
    push_cast at ht ⊢
    linarith only [ht,hv,hr,h.small,Nat.cast_nonneg (α:=ℝ) w,
      Nat.cast_nonneg (α:=ℝ) (gapRadius I m σ)]
  exact_mod_cast hx

end AH.Mosaic.Atlas
