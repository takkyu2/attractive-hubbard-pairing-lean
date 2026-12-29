module

public import Pairing.SeasonPrepare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One temperature threshold leaves room for a linear number of disjoint clock slabs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

local notation "𝒌₆" => (Trio.Sizes A' K q' W')
local notation "𝒌₈" => (Trio.angle A' q' W' m')
local notation "𝒌₉" => (β*AH.scale t U)

local notation "𝒍₄" => (Trio.schedule A')

def winter (K : ℝ) := 10^24 + 128*(256*(K+1)^2)

structure Coarse (A : ℕ) (τ : ℝ) (m : ℕ) : Prop where
  room : 32*Trio.runLength A ≤ side m
  slow : 1 ≤ τ / side m
  fast : τ / side m ≤ 4/3

local notation "𝒍₀" => (winter K₃ ≤ ν*𝒌₉)

theorem winter_base (K : ℝ) : 10^24 ≤ winter K := by unfold winter; exact le_add_of_nonneg_right (by positivity)

theorem Season.coarse (h : 𝕋₅) (ht : 0 < t) (hU : 0 < U) (hb : 𝒍₀) :
    0 < β ∧ ∃ j, Coarse A' 𝒌₉ j := by
  have hv := h.coupled.cold.pos
  have hj : 0 < AH.scale t U := by unfold AH.scale; positivity
  have he := (winter_base K₃).trans hb
  have hτ : 0 < 𝒌₉ := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 10^24).trans_le he) hv.le
  refine ⟨pos_of_mul_pos_left hτ hj.le,?_⟩
  have hr : ν*(w:ℝ)^2 ≤ 256*(K₃+1)^2 := h.width.symm ▸ h.coupled.upper
  have ha : 16*𝒍₄ ≤ 𝒌₉ := by
    apply le_of_mul_le_mul_left _ hv
    unfold winter at hb
    linarith only [hr,hb,mul_le_mul_of_nonneg_left h.regime.time hv.le]
  have hu : ((8*(16*(A'+1))+4:ℕ):ℝ) ≤ 𝒌₉ := by
    unfold Trio.schedule Trio.runLength at ha
    push_cast at ha ⊢
    linarith only [ha,Nat.cast_nonneg (α := ℝ) A']
  obtain ⟨j,h₁,h₂,h₃⟩ := Trio.coarse hu
  exact ⟨j,by unfold Trio.runLength; omega,h₂,h₃⟩

theorem Coarse.angle {τ : ℝ} (h : Coarse A' τ m') (s : 𝒌₆) :
    𝒌₈ ∈ Set.Icc (0:ℝ) (1/4) := by
  apply s.angle_mem
  have ht := h.room
  unfold Trio.runLength at ht
  omega

end AH.Mosaic.Atlas
