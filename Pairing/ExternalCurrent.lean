module

public import Pairing.CurrentAccess
public import Pairing.CurrentSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the currents of two full matrices through their common exterior -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

open Patch
variable {M D P E : SqR σ} {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}

variable {Ω X : Type} [Fintype Ω] {g : Gauge X} {f : σ → X}
  {L : Matrix κ Ω ℝ} {R : Matrix Ω κ ℝ} {W : SqR Ω}
  {H a b C : ℝ} {Q Q' : SqR σ}

local notation "K" => change M P r c r' c' v w
local notation "F" => changeRate M D P E r c r' c' v w
local notation "T" => veil (left L) (right R) b
local notation "G" => Matrix.submatrix M⁻¹ w v

theorem external_current
    (h : Chart r v) (j : Chart c w) (h' : Chart r' v) (j' : Chart c' w)
    (hm : M.det ≠ 0) (hp : P.det ≠ 0)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (P.submatrix r' c').det ≠ 0)
    (he : M.submatrix v w = P.submatrix v w)
    (hd : D.submatrix v w = E.submatrix v w)
    (hw : Profile W C) (hu : ∀ i j, W i j ≤ 1)
    (hx : Access W L R (Q.submatrix w v) H) (hn : 0 ≤ a) (hf : a ≤ b)
    (hc : 2 * (a*H*C^2) ≤ 1)
    (hk : Controls (g.lift (f ∘ v) (f ∘ w) K) (coat L W R a))
    (hh : Controls (g.lift f f M⁻¹) Q)
    (hq : Controls Q' Q')
    (hl : ∀ z, g.Pays (f ∘ w) (g.atCut z (f ∘ v) (f ∘ w) K F) T z)
    (hi : ∀ z, g.Pays f (g.atCut z f f M⁻¹ (rateInv M D)) Q' z) :
    |observe P E - observe M D - (observe (P.submatrix r' c') (E.submatrix r' c') -
      observe (M.submatrix r c) (D.submatrix r c))| * g.save ≤
      tripleCost (b * tension (left L) (right R) ((Q+Q').submatrix w v)) := by
  have hj : Controls (g.lift (f ∘ w) (f ∘ v) G) (Q.submatrix w v) :=
    fun i j => hh (w i) (v j)
  have hj' : Controls (Q'.submatrix w v) (Q'.submatrix w v) :=
    fun i j => hq (w i) (v j)
  have hz (z : X) :
      g.Pays (f ∘ v) (g.atCut z (f ∘ w) (f ∘ v) G ((rateInv M D).submatrix w v))
        (Q'.submatrix w v) z := by
    rw [Gauge.cut_part]
    exact fun i j => hi z (w i) (v j)
  obtain ⟨hy,hb⟩ := Gauge.kernel_estimate hw hu hx hn hf hc hk hj hj' hl hz
  rw [split_current h j h' j' hm hp ha ha' he hd hy]
  exact hb

end AH.Wick.Flux
