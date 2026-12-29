module

public import Pairing.Scene
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite family of exteriors with a randomized selection and a common hopping model -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝒩" => Node X I (side n)

variable [Fintype Ω]

structure Edition (C J Ω : Type) [Fintype Ω] (δ : I → X) (n : ℕ) (t U μ β : ℝ) (i₀ : I) where
  scene : J → Scene C X I n
  coin : J → Ω
  prob : Ω → ℝ
  nn : ∀ z, 0 ≤ prob z
  norm : ∑ z, prob z = 1
  pos : ∀ T : Record X (side n), 0 ≤ Records.mass U β T
  checked : ∀ j, (scene j).Verified δ t U μ β i₀

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕊" => Edition.scene D₀ j
local notation "𝕃" => Scene.L 𝕊
local notation "𝕆" => Edition.coin D₀
local notation "𝕡" => Edition.prob D₀

def stencil : Stencil C J 𝒩 where
  L j := (D₀.scene j).L
  A j := (D₀.scene j).ends
  M j := (D₀.scene j).matrix δ t U μ β i₀
  P j := ⟨(D₀.scene j).tests.R,(D₀.scene j).tests.rank,(D₀.scene j).tests.test⟩
  initial j := (D₀.scene j).start
  paths j := (D₀.scene j).initial
  scale j := 𝕡 (𝕆 j) * Records.mass U β (D₀.scene j).anchor
  nn _ := mul_nonneg (D₀.nn _) (D₀.pos _)

local notation "𝕎" => Edition.stencil D₀

theorem prepared (j : J) : (𝕎).prepared j := by
  intro r w hw f h
  have hs := D₀.checked j
  exact ⟨hs.stable _ _ _ hw h.2 ∅,hs.stable _ _ _ hw h.2 univ⟩

def central (p : Bool → X) (τ : Stamp (side n) (width X I)) :=
  ∀ j, (D₀.scene j).central p τ

def closed (j : J) (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths) :=
  (D₀.scene j).full r (shut _) f

def opened (z : Bool) (j : J) (i : (D₀.scene j).L.I)
    (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths) :=
  (D₀.scene j).full r (cut i z) f

theorem scale (r : (𝕃).Perm) (w : (𝕃).I → Option Bool) (f : (𝕃).Paths) :
    (𝕎).scale j = 𝕡 (𝕆 j) * Records.mass U β ((𝕊).full r w f) :=
  congrArg (_ * ·) (((D₀.checked j).clock r w f).mass_eq U β)

end Edition

end AH.Fibre.Lane
