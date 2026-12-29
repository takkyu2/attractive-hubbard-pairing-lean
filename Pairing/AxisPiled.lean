module

public import Pairing.SeasonMesh
public import Pairing.AxisFoliation
public import Pairing.VeilSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cofinal electronic runs on foliated cubic torus -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : (Fin 3)}
local notation "d₄" => Fintype.card (Fin 3)
local notation "𝕋" => (Protocol (Fin 3) K₃ v b₄ q p H r)
local notation "𝕋₁" => (tighten (tighten p))
local notation "𝕋₂" => (tighten (tighten 𝕋₁))
local notation "𝕋₅" => (Season (Fin 3) K₃ v b₄ q p H r ν m w σ a' A')
local notation "𝕋₈" => (baseDensity (Fin 3) K₃ ν)
local notation "𝕋₉" => (Census.Face.readDelay (d₄:ℝ) (𝕋₈/10^20))

local notation "B₉" => (r+pad m+1+1)
local notation "𝒌₀" => (Trio.runLength A' + 1)
local notation "𝒌₁" => (budget d₄ w B₉)
local notation "𝒌₂" => (rimMax d₄ 𝒌₁ 𝒌₀)
local notation "𝒌₃" => (widthBound d₄ w (r+pad m+1) + 𝒌₀)
local notation "𝒌₄" => (targetPrice 𝕋₂ B₉)
local notation "𝒌₅" => (Trio.Offer i A' K q' W' 𝒌₁ 𝒌₂ 300 𝒌₃ 𝒌₄ η 256 ξ)
local notation "𝒌₆" => (Trio.Sizes A' K q' W')
local notation "𝒌₇" => ((4/3)/(q':ℝ) ≤ 𝕋₉)

theorem Season.piled [NeZero w] (h : 𝕋₅)
    (s : 𝒌₆) (hd : 𝒌₇) (ho : 𝒌₅) (he : 0 < ξ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      winter K₃ ≤ ν*(β*AH.scale t U) →
      ∃ z, Coarse A' (β*AH.scale t U) z ∧ ∀ l, 16*(4*w) ≤ side l →
        ∀ R : ℕ, ∃ᶠ j in atTop, ∃ k L h, R+1 ∣ k ∧
          Run (Spectral.cube l) (stack3 (side l/(4*w)-4) i) i K₃ v b₄ q p H ν σ
            t U (chem 3 t U ν) β η r m w a' A' K q' W' z j k L h := by
  obtain ⟨e,h₁,h₂⟩ := h.stock
  refine ⟨min e ξ,lt_min h₁ he,?_⟩
  intro t U β ht hU hx hb
  obtain ⟨hβ,z,hz⟩ := h.coarse ht hU hb
  refine ⟨z,hz,?_⟩
  intro l hl R
  have hw : 4*w ≤ side l := by omega
  have hh := h₂ t U β ht hU (lt_min_iff.mp hx).1 hb l hw _ (hz.angle s)
  have hu := Mosaic.mesh (Nat.mul_pos (by decide : 0 < 4) (Nat.pos_of_ne_zero (NeZero.ne w))) hl
  exact h.mesh (Spectral.cube l) (stack3 _ i) s hd ho ht hU (lt_min_iff.mp hx).2 hβ hz
    (by simp) (simple_cubic _) hw hu (strata_growth _) (hh.mono fun _ h => h.2 i) R

end AH.Mosaic.Atlas
