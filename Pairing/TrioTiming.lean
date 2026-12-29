module

public import Pairing.TrioRoom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Window hypotheses shared by the simultaneous selection and exit tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices
local notation "N₇" => side n

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "ξ₇" => F.cut i false
local notation "ζ₇" => F.cut j true

variable {a m N M K A h k' : ℕ} {b' H η ν β μ t' U D₀ R : ℝ}
    {i₀ j₀ : Fin p} {δ : I → X}
local notation "𝑬₈" => (Survey e δ f 𝓢₇ 𝓓₇ t' U μ β ν η K M L h H D₀ R ξ₇ ζ₇ m k' a A b')

local notation "V₈" => Fintype.card X

structure Timing (F : Trio n p) (δ : I → X) (t U μ β ν η H D R b' : ℝ)
    (i j : Fin p) (K L h a m k A : ℕ) : Prop where
  bounds : Collection.Bounds δ t U μ β ν H b' F.full.indices L h a m k A
  order : i ≤ j
  shelter : F.sheltered i j L a k (Fintype.card X)
  positive : 0 < L
  reserve : 3*L < F.edge
  band : Band F.full.indices (fun _ : Unit => F.bins) (β*scale t U) H D (2^K)
  room : ((2:ℝ)^K)^2 * duration (F.full.indices ∩ F.reserved) (β*scale t U) ≤ 1
  fine : Fine D η (dilate t U)
  accuracy : 0 < η
  small : η ≤ 1/2
  length : 0 ≤ H
  extra : 0 ≤ R
  slack : duration F.full.indices (β*scale t U) ≤
    (((F.cut j true).val:ℝ)-(F.cut i false).val-L)*(dt (side n)*(β*scale t U))+R
  residual : (2*F.edge+(L:ℝ))*(dt (side n)*(β*scale t U)) ≤ R
  ticks : ∀ b, 2*(Fintype.card I:ℝ)*Heat.ticks F.bins (β*scale t U) b ≤ 1

variable {F} (z : (F.Timing δ t' U μ β ν η H D₀ R b' i j K L h a m k' A))
include z

theorem Timing.ribbon : Ribbon 𝓢₇ 𝓓₇ L := F.ribbon z.positive (by have := z.reserve; omega)

theorem Timing.survey [Fintype J] (i' : I) (hw : Group.width f M) : 𝑬₈ := by
  have g := z.bounds
  exact ⟨g.ht,g.hu,g.hβ,g.hn,g.hv,g.hμ,Fintype.card_pos_iff.mpr ⟨i'⟩,z.accuracy,z.small,
    hw,g.hsim,z.fine,g.hgap,z.ribbon,z.length,g.hS,z.band.floor (),z.band.cap (),
    z.extra,z.slack,g.hI,g.he,g.hk,g.hy,g.hbb,g.hyb,g.hw,g.he₀,g.hd₀,g.hm⟩

theorem Timing.safe : (ζ₇).val+2*V₈ < N₇ := by
  obtain ⟨u,v,_,_,he⟩ := z.shelter
  exact lt_of_le_of_lt ((Nat.le_add_right ..).trans he) v.isLt

end AH.Census.Group.Trio
