module

public import Pairing.MeterGallery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regularity and the logarithmic determinant comparison under the same tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "E₀" => boosted t β Y m
local notation "B₁" => crossing t β m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "Q₀" => (Matrix.map (A⁻¹) abs)
local notation "W₀" => envelope d b
local notation "a₀" => (1/Y^1500)
local notation "P₀" => dialPad f t β m k T
local notation "P₁" => dialPad h t β m k T
local notation "H₀" => (8*E₀)
local notation "tf" => (f = head δ ∨ f = tail δ)
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Gallery.compare :
    Comparison A A' u v u' v'
      (fun z : S => edgeMeasure (tail δ) t β k T z.val)
      (fun z : S => edgeMeasure (head δ) t β k T z.val)
      (Matrix.submatrix W₀ Subtype.val Subtype.val)
      (a₀ * defectLimit t β m * 393216) H₀ 393216 := by
  obtain ⟨hb,hy,he,hl,hd⟩ := G.pos
  have hs := (bank_operating G.hy hl G.spacing).2.2.2
  exact G.bank.compare G.cover G.old G.new G.regular G.major Subtype.val_injective
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn)
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn)
    G.left G.right G.charge (by positivity) hd (by positivity)
    (fun x _ => LitAt.pair G.grid hb hy (.inl (G.lit _ x.property)) _ _ (.inr rfl) (.inl rfl)) hs

theorem Gallery.pad (hf : tf) : Pad π₁ P₀ B₁ :=
  dial_pad G.mesh G.part G.hd G.ht G.hβ hf

theorem Gallery.cross {P R : Matrix (Point X I (side n)) (Label m X) ℝ}
    (hf : tf) (hh : th) (hp : Controls P P₀) (hr : Controls R P₁)
    (hs : ∀ x y i j, P i x ≠ 0 → R j y ≠ 0 → x ∈ S ∨ y ∈ S) :
    Controls (Pᵀ * Q₀ * R) (H₀ • W₀) := by
  obtain ⟨hb,hy,he,_⟩ := G.pos
  apply Pad.test (G := Q₀) hp hr (Controls.reflect fun _ _ => abs_nonneg _) (by positivity) G.major.nn
  intro x y i j hi hj
  refine (double_entry P₁ P₀ᵀ Q₀ x y).le.trans ?_
  exact LitAt.pair G.grid hb hy ((hs x y i j hi hj).imp (G.lit x) (G.lit y)) h f hh hf

end AH.Sweep.Beacon
