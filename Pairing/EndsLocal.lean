module

public import Pairing.EndsRim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local comparison with other forced sources on both sides of the perimeter -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
local notation "dₚ" => Veil.route (length g) p
open Census

open Wick.Clock
variable {C D' : Ends (Point X I (side n))} {s : ℝ}
local notation "F₀" => Ends.put C M₀ s
local notation "F₂" => Ends.put D' M₂ s

include he hk
set_option maxHeartbeats 1150000 in
theorem local_lookout (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 1024 ≤ Y)
    (hb : 256 ≤ b) (hb' : Y ≤ b^16) (hw : β*t/(side m:ℝ) ≤ Y^101)
    (hL : 8*L+1 ≤ k) (hT : (occupiedSteps T).card ≤ L)
    (hm : (F₀).det ≠ 0) (hlink : Ends.Tied C D' r₁ c₁ χ)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : Insulated dₚ S k r₁ c₁)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : Rapid (island F₀ r₁ c₁) π₀ dₚ b Y)
    (hg' : Rapid (island F₂ r₂ c₂) π₀ dₚ b Y)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A F₀).det ≠ 0) (ha' : (pulled Λ₂ A' F₂).det ≠ 0)
    (hper : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hobs : ∀ z ∈ B, Readable δ t β b Y k dₚ T F₀ z) :
    Lookout δ t β b Y k dₚ T F₀ F₂ r₁ c₁ r₂ c₂ χ B := by
  have hd' := he'.affected hd δ t U μ β i
  have hpp : Insulated dₚ S k r₂ c₂ := by
    intro y z hz h
    rw [← hr,← hc]
    exact hp y z hz h
  have hdir : ∀ x y, dₚ x y ≤ length g x y := Veil.direct p _
  have h₀ := hp.depth g hdir hL hT
  have eq : occupiedSteps T = occupiedSteps T' := by
    ext z
    simp only [occupiedSteps,mem_filter,ne_eq,hd.empty]
  have h₁ := hpp.depth g hdir hL (eq ▸ hT : (occupiedSteps T').card ≤ L)
  have hf := wall_cover hh hh' h₀ h₁ hr hc fence_binary (hd.same_lines δ t U μ β) hd'
  obtain ⟨h₂,h₃⟩ := surface_tags he hk hh ht hβ hμ hper
  have h₄ := port_geometry p (geometry g)
  have h₅ := hlink.cover hf (fun u hu => (h₀.inside u hu).1) s
  have h₆ := (hlink.front M₀ s).buffer (buffered_rows g hp hdir hh (i := i))
  have hk₀ : masked χ M₂ M₂ := fun _ _ hn => (hn rfl).elim
  have h₇ := ((hlink.swap hr hc).back M₂ s).buffer (buffered_cols g hpp hdir h₄ hh' hk₀)
  have h₈ : Abrupt F₀ F₂ χ π₀ dₚ := by
    unfold Abrupt
    rw [hlink.wall_eq]
    exact cutoff_fixed g he hk hk₀ hdir hd'
  have h₉ := bank_bound h₄ hb hy hb' h₆ h₇ h₈ hg hg'
  refine ⟨h₄,port_profile g p hI (by linarith),ht,hβ,hy,by linarith,hw,h₅,hm,ha,ha',
    h₉.located h₅,?_,(hlink.front M₀ s).tags h₂,(hlink.back M₀ s).tags h₃,hobs⟩
  rw [hlink.wall_eq]
  exact defect_cost he hk hd' ht hβ hμ hI

end AH.Sweep.Beacon
