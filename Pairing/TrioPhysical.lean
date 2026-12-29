module

public import Pairing.TrioDelay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A physical scan on every aligned sufficiently fine clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "N₇" => side n

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "𝒱₀" => (denom q W)
local notation "𝓑₀" => (schedule A)
local notation "𝔏₀" => (bottom q W)

local notation "𝓐₁" => (Focus i j q)

variable {F} (z : F.Aligned A K q W m k)
include z

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] {δ : I → X}
    {t₀ U β μ ν η b' : ℝ}
local notation "U₁" => (β*scale t₀ U)
local notation "x₁" => (dt N₇*(β*U/2))
local notation "Y₁" => (dilate t₀ U)
local notation "d₁" => Fintype.card I
local notation "X₁" => Fintype.card X
local notation "s₁" => (U₁/(side m:ℝ))
local notation "𝕵₁" => (F.Timing δ t₀ U μ β ν η 𝓑₀ 𝔏₀ 8 b' i j K L h a m k Z)

theorem Aligned.timing (hf : 𝓐₁) (hq : 8 ≤ q) (hd : d₁ ≤ 3) (hs : Simple δ)
    (ht : 0 < t₀) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
    (hμ : μ = chem d₁ t₀ U ν) (hμ' : μ+U/2 ≤ 0) (hη : 0 < η) (hη' : η ≤ 1/2)
    (h₀ : 300 ≤ a) (hb : 256 ≤ b') (hy : 1024 ≤ Y₁) (hb' : b'^(Z+8) ≤ Y₁)
    (h₁ : Fine 𝔏₀ η Y₁) (h₂ : 12*collar a*𝒱₀ ≤ Y₁^199)
    (hl : 1 ≤ s₁) (hh : s₁ ≤ 4/3)
    (hm : ∀ R : Record X N₇, 0 ≤ Records.mass U β R)
    (hk : 8*X₁ ≤ k) (hg : GapScales x₁ Y₁ L h) : 𝕵₁ := by
  have hp : 0 < U₁ := by unfold scale; positivity
  obtain ⟨h₃,h₄⟩ := z.guards hp hl (physical_scale n ht hU β) hg h₂
  have h₅ : L ≤ F.edge := by omega
  have hB := z.band hp.le hl hh
  exact ⟨⟨z.mesh,z.pos,hd,hs,ht,hβ,hU,hn,hv,hμ,hy,hb,hb',hl,by linarith only [hh,hy],
    h₀,hg,hB.length,hm,hμ'⟩,hf.order,z.sheltered hf h₄ hk,by have := hg.fits; omega,h₃,hB,
    z.tiny hp.le hh,h₁,hη,hη',by unfold schedule; positivity,by norm_num,
    z.slack hf hp.le hh h₅,(z.unused hp.le hh h₅).trans (by norm_num),z.ticks hp.le hh hq hd⟩

end AH.Census.Group.Trio
