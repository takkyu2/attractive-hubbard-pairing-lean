module

public import Pairing.PulseAmount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local volume estimates from the initial record and the interval stock -/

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
local notation "𝓩" => array T G V l₀ l₁
local notation "𝓡₀" => origin Λ 𝓩
local notation "𝓒₀" => position Λ 𝓩

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}
local notation "χ₀" => Beacon.fence (n := n) (I := I) S₀ k₀

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}

variable (grid₀ : Spectral.Grid δ (side l))
local notation "dₚ" => Veil.route (Beacon.length grid₀) p₀

namespace InteriorMove

variable (g : InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L)
include g

theorem volume (hs : ∀ s ∈ G, s.site ∈ P) (ht : ∀ s ∈ G, ∀ i ∈ track T₀ s, Wire.zIndex n i ∈ R)
    (hc : P.card ≤ M₀) :
    (spread I T 𝓩 univ).card ≤ M₀*R.card := by
  have hv : ∀ s ∈ G, track T s ⊆ R.image (Wire.zIndex n).symm := by
    intro s hh
    rw [← g.use.clock.same_track]
    exact fun i hi => mem_image.mpr ⟨_,ht s hh i hi,(Wire.zIndex n).symm_apply_apply i⟩
  exact (g.use.build.extent hs hv).trans (Nat.mul_le_mul hc card_image_le)

include grid₀ in
theorem depth (ht : 0 < t) (hu : 0 < U) (hy : 1024 ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he : side n = side m * k₀) (hk : 0 < k₀)
    (hgap : 𝓖) (hT : (occupiedSteps T₀).card ≤ L)
    (hp : ∀ u, ∀ z ∈ S₀, dₚ (Beacon.labelAt m k₀ u) z < 4096 → through G u) :
    deep δ T 𝓡₀ 𝓒₀ L 300 χ₀ := by
  have hq : z₀ := by rw [← Photo.occupied g.use.clock]; exact hT
  exact (g.buffer hp).depth grid₀ (Veil.direct p₀ _) (Beacon.band_room ht hu hy hw he hk hgap) hq

end InteriorMove

end Pulse
end AH.Census.Group
