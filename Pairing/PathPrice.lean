module

public import Pairing.CutRatio
public import Pairing.StrandEdit
public import Pairing.SquaredPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Erasing prescribed curves in the original two-color ensemble -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Wick.Clock.ArrayCore Census Census.Group


variable {n m l k L a : ℕ}
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
  {σ κ : Type} [Fintype σ] [Fintype κ] [LinearOrder σ]
  {S B : Finset (Label m X)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X}
  {z : κ → ℕ} {v : ∀ j, Fin (z j+2) → σ}
  {u w : Stamp (side n) (width X I)} {γ : κ → Stamp (side n) (width X I) → X}
  {f h : κ → Point X I (side n)}
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T
open Wick.Clock.Strands
local notation "E₁" => Clock.Paths.used v
local notation "V" => retained (I := I) (N := side n) A E₁
local notation "s₁" => lastSpan A (Clock.Paths.finish v)
local notation "d₁" => firstSpan A (Clock.Paths.start v)
local notation "T₂" => toggle (Clock.swept u w γ) T
local notation "ℛ₂" => finePins I T₂
local notation "C" => Clock.Rewire.blocks A ℛ₂ V s₁ d₁
local notation "χ" => (fence (n := n) (I := I) S k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

variable (he : side n = side m * k) (hk : 0 < k)
include he hk

set_option maxHeartbeats 1400000 in
theorem path_price {K M r D : ℕ} {ν H : ℝ} {R : Finset (Coord n)}
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ)
    (ht : 0 < t) (hβ : 0 < β) (hu : 0 < U)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b) (hyb : b^(D+8) ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L)
    (hh : Tiled (finePins I T) Λ A)
    (hp : deep δ T r₁ c₁ L a χ)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hi : isolated δ T A) (hw' : (spread I T A univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hl : ∀ j, (foot I T (A j)).card ≤ 4*L)
    (hq : (univ.filter fun j => (pieces Λ A j).charged).card ≤ K)
    (hreg : ∀ j, Clock.Piece.regular (Y^51) (pieces Λ A j))
    (hm : 0 ≤ Records.mass U β T)
    (p : Clock.Paths A u z v) (hγ : ∀ j a, Clock.follows (γ j) (A (v j a)))
    (hw₁ : ∀ j, (A (Clock.Paths.finish v j)).enters.1 ≤ w ∧
      w < (A (Clock.Paths.finish v j)).leaves.1)
    (hW : ∀ x, Clock.swept u w γ x → χ x = 0)
    (cu : ClearCuts δ T A V s₁ d₁)
    (hsize : ∀ j, (track T (s₁ j)).card + (track T (d₁ j)).card ≤ 4*L)
    (hs : ∀ j, ∃ p, (s₁ j).pos p = f j)
    (hd' : ∀ j, ∃ p, (d₁ j).pos p = h j)
    (hx : ∀ j, χ (f j) = 0) (hz : ∀ j, χ (h j) = 0)
    (hD : ∀ j, length g (π₀ (f j)) (π₀ (h j)) ≤ D) :
    original δ t U μ β i T ≤
      (∏ j ∈ E₁, (pieces Λ A j).volume^2) *
      Real.exp (2*(mainCost δ t U μ β T A - mainCost δ t U μ β T₂ C) +
        2*(innerError d₀ K M H Y (dt (side n) * (β*U/2)) +
          (innerError d₀ (K + Fintype.card κ) M H Y (dt (side n) * (β*U/2)) +
            ((B.card:ℝ)/Y^800)/2))) * forced δ t U μ β i f h T₂ := by
  have h₁ := (p.strands hh).assembled hh
  rw [recover_toggle p hγ hw₁ hh] at h₁
  have h₂ := toggle_clock (Clock.swept u w γ) T
  obtain ⟨hdet,hcost⟩ := cut_ratio g he hk hI hsim ht hβ hu hn hv hμ hy hbb hyb hw he₀ hd₀
    hgap hT hh hp hb hB hobs hi hw' hS hl hq hreg h₂ (toggle_local _ T hW) h₁ cu hsize hs hd' hx hz hD
  rw [erased_volume] at hcost
  exact paired_price h₂ hm (q := fun j => (pieces Λ A j).volume)
    (fun j _ => (Clock.Piece.abs_det (hreg j)).2.ne') hdet hcost

end AH.Sweep.Beacon
