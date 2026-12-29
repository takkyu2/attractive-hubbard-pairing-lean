module

public import Pairing.LooseNeedle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All pairs of ports of a prescribed tile, including the unmatched boundary row -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}

open Wick.Clock
variable {j : κ → σ}
local notation "H₀" => raisedLinks Λ f q s
local notation "P" => pieces H₀ A
local notation "xs" => x Λ A
local notation "ys" => y Λ A
local notation "xt" => ((recode Λ H₀ A) ∘ xs)
local notation "yt" => ((recode Λ H₀ A) ∘ ys)
local notation "R₀" => (Y^51)

theorem needle_ports {x y : Strip X I (side n)} {a : x.Idx} {e : y.Idx}
    (hs : 0 < s) (h : (Placed.move x y).valid (finePins I T))
    (hl : (foot I T (.move x y)).card ≤ 4*L)
    (hh : W.submatrix x.pos y.pos = needle a e s) :
    ∀ i j : ((Placed.move x y).tile W).Port,
      close δ T L ((Placed.move x y).target W i) ((Placed.move x y).source W j) ∨
        |((Placed.move x y).tile W).core⁻¹ i j| ≤ 1/s := by
  change ∀ i j : Span.JoinedIdx x y, close δ T L (x.column y i) (x.paired y j) ∨
    |(unitMove (W.submatrix x.pos y.pos))⁻¹ i j| ≤ 1/s
  rw [hh]
  exact needle_local hs h hl

omit [Fintype σ] [LinearOrder σ] in
theorem loose_ports (hs : 1 ≤ s) (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L)
    (hq : ∀ z ∉ Set.range j, Clock.Piece.regular R₀ (pieces Λ A z)) (z : σ) :
    ∀ i y : ((A z).tile H₀).Port,
      close δ T L ((A z).target H₀ i) ((A z).source H₀ y) ∨
        |((A z).tile H₀).core⁻¹ i y| ≤ 1/s := by
  by_cases hz : z ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hz
    obtain ⟨x,y,he,⟨i,hi⟩,⟨e,hv⟩,hn⟩ := (gs.gap a).opening
    have h := hh.valid (j a)
    have hb := hl (j a)
    have hc := gs.at_gap hh s a he hi hv hn
    rw [he] at h hb ⊢
    exact needle_ports (zero_lt_one.trans_le hs) h hb hc
  intro i y
  obtain ⟨i,rfl⟩ := ((A z).relabel Λ H₀).surjective i
  obtain ⟨y,rfl⟩ := ((A z).relabel Λ H₀).surjective y
  left
  rw [Placed.relabel_source,Placed.relabel_target]
  exact near_tile (hh.valid z) (hq z hz) (hl z) i y

end AH.Sweep.Beacon
