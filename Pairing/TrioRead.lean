module

public import Pairing.TrioDuration
public import Pairing.TrioTiming
public import Pairing.SubPrepared
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single local clock test serves both subribbons and all three occupations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}

variable {c d r s : ℕ}

variable {w : ℕ}

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕎₈" => (z.partition (flank_eq v₀.room))

open Heat.Motion Heat.Motion.Passage
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
local notation "𝔹₄" => (F.bins ∘ Heat.Windows.first 𝕎₈)
local notation "𝔹₅" => (F.bins ∘ Heat.Windows.second 𝕎₈)

local notation "𝔽₀" => ((F.portion (And.left (Views.lengths z v₀))))
local notation "𝔽₁" => ((F.portion (And.right (Views.lengths z v₀))))
local notation "𝔽₂" => (Bin.indices (Trio.full 𝔽₀))
local notation "𝔽₃" => (Bin.indices (Trio.full 𝔽₁))

variable {J C : Type} {e : J ↪ X} {δ : I → X} {f : J → C} {c₀ : C}
  {T : Record X (side n)} {t' U β η μ ν H D₀ R b' : ℝ}
  {a₀ Z₀ : ℕ}
local notation "𝔽₄" => (Prepared e δ f c₀ 𝓢₇ 𝓓₇ T K L h t' U β η)
local notation "𝔽₅" => (Prepared e δ f c₀ 𝔽₂ 𝔹₄ T K L h t' U β η)
local notation "𝔽₆" => (Prepared e δ f c₀ 𝔽₃ 𝔹₅ T K L h t' U β η)
local notation "𝔽₇" => (F.Timing δ t' U μ β ν η H D₀ R b' i j K L h a₀ m k Z₀)

theorem Views.prepare (ha : 0 < a) (hc : 𝔽₇) (hp : 𝔽₄) : 𝔽₅ ∧ 𝔽₆ := by
  obtain ⟨hl,hr,_⟩ := v₀.ribbons z ha hc.positive (by have := hc.reserve; omega)
  have h₁ : Function.Injective (𝕎₈).first :=
    fun _ _ he => Sum.inl.inj (Sum.inl.inj ((𝕎₈).injective he))
  have h₂ : Function.Injective (𝕎₈).second :=
    fun _ _ he => Sum.inr.inj (Sum.inl.inj ((𝕎₈).injective he))
  have g := hc.bounds
  exact ⟨hp.restrict hc.ribbon h₁ hl g.ht g.hu g.hβ hc.fine g.hgap hc.accuracy (hc.band.floor ()),
    hp.restrict hc.ribbon h₂ hr g.ht g.hu g.hβ hc.fine g.hgap hc.accuracy (hc.band.floor ())⟩

theorem Reading.read (u₀ : Reading F i j k r) (hc : 𝔽₇) (hp : 𝔽₄)
    (hu : T u₀.row = none) {y : J} (hy : f y = c₀) :
    Face.copied (F.bins (u₀.pre,some true)) T (e y) (Face.present I T u₀.row (e y)) ∧
    Face.copied (F.bins (u₀.post,some false)) T (e y) (Face.present I T u₀.row (e y)) :=
  hc.ribbon.stamp hp.clean.read.pins hy u₀.left u₀.right hp.clean.join hu

end AH.Census.Group.Trio
