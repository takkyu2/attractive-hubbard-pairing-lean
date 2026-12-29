module

public import Pairing.SeasonRun
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every fitting offset produces aligned views on the same physical run -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I

local notation "𝒌₀" => (Trio.runLength A' + 1)
local notation "𝒌₃" => (widthBound d₄ w (r+pad m+1) + 𝒌₀)

local notation "𝒍₂" => (Trio.runLength A')
local notation "𝒍₃" => (Trio.periods A' q')
local notation "𝒍₄" => (Trio.schedule A')

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
    {l : ℕ} (G : Spectral.Grid δ (side l))

variable {C : Type} [Fintype C] {d : C → C → ℕ} {n n' k' h' L' l' : ℕ}
    (A : Atlas I C n d) [NeZero w]
local notation "𝒏₄" => (fun a b x y => Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' a b x y)
local notation "𝒏₅" => (𝒏₄ n' k' L' h')
local notation "𝒏₆" => (side n')

variable {G A} {o : X} {j : ℕ}
local notation "𝒐₀" => (Trio n' 𝒍₃)
local notation "𝒐₁" => (Fin 𝒍₃)
local notation "𝒐₂" => (Trio.bottom q' W')
local notation "𝒐₃" => (fun (F : Trio n' 𝒍₃) a b => Trio.Timing F δ t U μ β ν η 𝒍₄ 𝒐₂ 8 256 a b K L' h' 300 m' k' 𝒌₃)
local notation "𝒐₄" => (j+𝒍₂*k' ≤ 𝒏₆)

theorem Run.scan (h : 𝒏₅) (hj : 𝒐₄) :
    ∃ (F : 𝒐₀) (x y : 𝒐₁), F.offset = j ∧ F.Aligned A' K q' W' m' k' ∧
      Trio.Focus x y q' ∧ 𝒐₃ F x y ∧ Nonempty (Trio.Views F x y k' A' a') := by
  obtain ⟨F,x,y,ho,ha,hf,_,hc⟩ :=
    h.conditions.scan h.sizes h.rows h.pos h.divide (h.samples 0).fine hj
  refine ⟨F,x,y,ho,ha,hf,hc _ _ h.gap,?_⟩
  have he := h.season.block
  have he' := h.season.scale
  subst A' a'
  exact ha.production hf h.season.large

end AH.Mosaic.Atlas
