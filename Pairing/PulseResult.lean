module

public import Pairing.PulseOuter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-edit determinant estimate expressed entirely in the interval inventories -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "𝓒" => Set.range (position M A)
local notation "d₀" => Fintype.card I

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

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
local notation "𝓩₂" => array T' G V' l₂ l₃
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
local notation "𝓑" => massCost δ t U μ β T 𝓩 V
local notation "𝓑₂" => massCost δ t U μ β T' 𝓩₂ V'
local notation "E₀" => Beacon.innerError d₀ K M₀ H Y (dt (side n)*(β*U/2))
local notation "p₁" => Real.log (D₁.value A₁)
local notation "p₂" => Real.log (D₂.value A₂)

variable (grid₀ : Spectral.Grid δ (side l))
local notation "dₚ" => Veil.route (Beacon.length grid₀) p₀

namespace InteriorMove

open Filter

include grid₀ in
set_option maxHeartbeats 1600000 in
theorem price
    (g : h₆) (g' : h₇)
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hb : 256 ≤ b₀) (hyb : b₀^16 = Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (hw' : β*scale t U/(side m:ℝ) ≤ Y)
    (he : side n = side m * k₀) (hk : 0 < k₀)
    (hgap : 𝓖) (hT : (occupiedSteps T₀).card ≤ L)
    (hm : D₁.valid A₁) (hm' : D₂.valid A₂)
    (hp : ∀ u, ∀ z ∈ S₀, dₚ (Beacon.labelAt m k₀ u) z < 4096 → through G u)
    (hd : changesIn I T T' χ₀)
    (hh : ∀ u v, D₁.port u v ∨ D₂.port u v → χ₀ u = χ₀ v)
    (he' : ∀ u v, χ₀ u ≠ 0 → (D₁.port u v ↔ D₂.port u v))
    (hper : Beacon.perimeter m k₀ A₁ 𝓡₀ 𝓒₀ ⊆ W)
    (hobs : ∀ᶠ a in atTop, ∀ z ∈ W, Beacon.Readable δ t β b₀ Y k₀ dₚ T (D₁.put A₁ a) z)
    (hs : ∀ s ∈ G, (track T₀ s).card ≤ 4*L)
    (hX : ∀ s ∈ G, s.site ∈ P) (hP : P.card ≤ M₀)
    (hR : ∀ s ∈ G, ∀ i ∈ track T₀ s, Wire.zIndex n i ∈ R)
    (hS : duration R (β*scale t U) ≤ H)
    (hK : V.card + Fintype.card 𝓘 ≤ K)
    (hK' : V'.card + Fintype.card 𝓘₂ ≤ K) :
    Photo.Matched δ T T' Λ Λ₂ 𝓩 𝓩₂ L ∧
    |p₂ - p₁ - (𝓑₂ - 𝓑)| ≤ 2*(E₀+E₀+((W.card:ℝ)/Y^800)/2) := by
  have hq : z₀ := by rw [← Photo.occupied g.use.clock]; exact hT
  have hdeep := g.depth grid₀ ht hu hy hw he hk hgap hT hp
  have hl : 0 < L := (Nat.zero_lt_succ _).trans_le hgap.fits
  refine ⟨g.match_cost g' hdeep hd hs hq hl,?_⟩
  obtain ⟨hr,hc,_⟩ := g.equal g' hdeep hd
  have hx := g.aligned g' hm.1 hm'.1 hr hc hh he'
  obtain ⟨j,hj,hz,hv₀⟩ := g.slots
  obtain ⟨j',hj',hz',hv₁⟩ := g'.slots
  let _ : LinearOrder (Part T G V 𝓘) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (Part T' G V' 𝓘₂) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have ha := g.use.build.tiled (M := Λ)
  have ha' := g'.use.build.tiled (M := Λ₂)
  rw [← slope ha ha' hv₀ hv₁]
  exact Beacon.local_price grid₀ he hk hI hsim ht hu hβ hn hv hμ hy hb hyb hw hw' hgap
    hq hm hm' hx ha ha' (g.buffer hp) hr hc (g.clock g') hd hper hobs g.use.alone
    g'.use.alone (g.short hs) (g'.short hs) hj hz hj' hz' (g.volume hX hR hP)
    (g'.volume hX hR hP) hS (g.count hK) (g'.count hK')

end InteriorMove

end Pulse
end AH.Census.Group
