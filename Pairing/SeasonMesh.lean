module

public import Pairing.SeasonRun
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cofinal runs simultaneously valid for every spatial shift and extra divisibility condition -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₁" => (tighten (tighten p))
local notation "𝕋₂" => (tighten (tighten 𝕋₁))
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')
local notation "𝕋₈" => (baseDensity I K₃ ν)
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
local notation "𝒌₈" => (Trio.angle A' q' W' m')
local notation "𝒌₉" => (β*AH.scale t U)

local notation "𝒍₁" => (Coarse A' 𝒌₉ m')
local notation "𝒍₃" => (Trio.periods A' q')

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
    {l : ℕ} (G : Spectral.Grid δ (side l))
local notation "𝒎₀" => (chem d₄ t U ν)
local notation "𝒎₁" => (4*w ≤ side l)
local notation "𝒎₂" => (Rations G i m w K₃ ν t U μ β 𝒌₈)

variable {C : Type} [Fintype C] {d : C → C → ℕ} {n n' k' h' L' l' : ℕ}
    (A : Atlas I C n d) [NeZero w]
local notation "𝒏₀" => (Mesh (side l) n (4*w))
local notation "𝒏₁" => (𝒍₃*2*(2*Fintype.card X+1)+3)
local notation "𝒏₄" => (fun a b x y => Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' a b x y)

theorem Season.mesh (z : 𝕋₅) (s : 𝒌₆) (hq : 𝒌₇) (hf : 𝒌₅)
    (ht : 0 < t) (hU : 0 < U) (hξ : t/U < ξ) (hβ : 0 < β) (hc : 𝒍₁)
    (hμ : μ = 𝒎₀) (hs : Simple δ) (hl : 𝒎₁)
    (h : 𝒏₀) (hg : Growth d 1) (he : ∀ᶠ j in atTop, 𝒎₂ j) (R : ℕ) :
    ∃ᶠ j in atTop, ∃ k L h, R+1 ∣ k ∧ 𝒏₄ j k L h := by
  have hν := z.coupled.cold
  have hi : d₄ ≤ 3 := by have := z.plan.dim; omega
  obtain ⟨h₁,h₂⟩ := A.obtain_samples (p := 𝕋₂) G h hg hf ht hU hξ hβ
    hν.pos.le hν.one hμ hs hi hc.slow hc.fast 𝒏₁
  have hm : Tendsto side atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id_eq,side]; omega) tendsto_id
  refine ((s.mesh m' R).and_eventually (hm.eventually (he.and h₂))).mono ?_
  rintro j ⟨⟨k,a,ha,hj,hk,hd,hR⟩,hr,hg'⟩
  obtain ⟨L',h',hx⟩ := (hg' 0).fine.2.2
  exact ⟨k,L',h',hR,z,hc,h,hg,hl,s,hq,⟨a,ha⟩,hj,hk,hd,hx,hr,h₁,hg'⟩

end AH.Mosaic.Atlas
