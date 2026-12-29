module

public import Pairing.PulseMoving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Read the electronic score using only the ordinary moves on a closed pair of records -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "𝓒" => Set.range (position M A)
local notation "d₀" => Fintype.card I

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓘" => Included D₁ G
local notation "𝓘₂" => Included D₂ G
local notation "𝓩" => array T G V l₀ l₁
local notation "𝓡₀" => origin Λ 𝓩
local notation "𝓒₀" => position Λ 𝓩
local notation "h₆" => InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L
local notation "h₇" => InteriorMove δ t U μ β T₀ T' G V' D₂ l₂ l₃ L

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}
local notation "χ₀" => Beacon.fence (n := n) (I := I) S₀ k₀

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}
local notation "A₁" => spacetime δ t U μ β i₀ T
local notation "A₂" => spacetime δ t U μ β i₀ T'

variable (grid₀ : Spectral.Grid δ (side l))
local notation "dₚ" => Veil.route (Beacon.length grid₀) p₀

namespace InteriorMove

open Filter

variable {D₇ : ℝ}
local notation "𝕷" => (panelPrice d₀ K (Fintype.card X) H Y)
local notation "𝕸" => Beacon.recordedPrice X l m 300 t β Y D₇ 𝕷 (Finset.card W)
local notation "𝕹" => (∑ z ∈ V, Beacon.stride δ i₀ z)
local notation "𝕺" => (∑ z ∈ V', Beacon.stride δ i₀ z)
local notation "𝕻" => Sweep.score δ t U μ β i₀

include grid₀ in
set_option maxHeartbeats 2550000 in
theorem drift
    (g : h₆) (g' : h₇)
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hb : 256 ≤ b₀) (hyb : b₀^16 = Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (hw' : β*scale t U/(side m:ℝ) ≤ Y)
    (he : side n = side m * k₀) (hk : 0 < k₀)
    (hgap : 𝓖) (hT : (occupiedSteps T₀).card ≤ L)
    (hm : (A₁).det ≠ 0)
    (hc : ∀ _ : D₁.idx, False) (hc' : ∀ _ : D₂.idx, False) (hm' : (A₂).det ≠ 0)
    (hp₀ : Beacon.length grid₀ (p₀ true) (p₀ false) ≤ 2)
    (hp : ∀ u, ∀ z ∈ S₀, dₚ (Beacon.labelAt m k₀ u) z < 4096 → through G u)
    (hd : changesIn I T T' χ₀)
    (hper : Beacon.perimeter m k₀ A₁ 𝓡₀ 𝓒₀ ⊆ W)
    (hobs : ∀ z ∈ W, Beacon.LitAt δ t β b₀ Y k₀ dₚ T A₁ z)
    (hs : ∀ s ∈ G, (track T₀ s).card ≤ 4*L)
    (hR : ∀ s ∈ G, ∀ i ∈ track T₀ s, Wire.zIndex n i ∈ R)
    (hS : duration R (β*scale t U) ≤ H) (hK : V.card ≤ K) (hK' : V'.card ≤ K)
    (hD : 1 ≤ D₇) (hsp : ∀ z ∈ W, Beacon.Spaced k₀ D₇ z.1 T) :
    |β * (𝕻 T' - 𝕻 T) - (𝕺 - 𝕹)| * Beacon.saving l ≤ 𝕸 := by
  have hq : z₀ := by rw [← Photo.occupied g.use.clock]; exact hT
  have hq' : (occupiedSteps T').card ≤ L := by rw [← Photo.occupied g'.use.clock]; exact hT
  have hdeep := g.depth grid₀ ht hu hy hw he hk hgap hT hp
  obtain ⟨hr₀,hc₀,hd'⟩ := g.equal g' hdeep hd
  have hd₀ : 48*degree d₀ ≤ Y := by
    have hi : (d₀:ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree; linarith
  obtain ⟨h₁,_,_,h₂⟩ := small_parameters ht hu (dilate_spec ht hu) hn hv hd₀
  rw [← hμ] at h₂
  have hμ' := (le_mul_of_one_le_right (abs_nonneg _) h₁).trans h₂
  have hle : b₀ ≤ Y := (le_self_pow₀ (by linarith : 1 ≤ b₀) (by decide : 16 ≠ 0)).trans_eq hyb
  let _ : LinearOrder (Part T G V 𝓘) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (Part T' G V' 𝓘₂) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h₃ := g.movement ht hu hβ hμ' hy hgap hc hs hR hS hK
  have h₄ := g'.movement ht hu hβ hμ' hy hgap hc' hs hR hS hK'
  have hx := Beacon.winding_lit grid₀ he hk hI ht hβ hn hv hμ hy hu hw hw'
    (by norm_num : 300 ≤ 300) hgap hq hq' h₃ h₄ hdeep hd' hr₀ hc₀ (g.clock g')
    hd hper hm hm' hb hle hp₀ hyb hobs hsim hD hsp
  rw [turns hc',turns hc] at hx
  exact hx

end InteriorMove

end Pulse
end AH.Census.Group
