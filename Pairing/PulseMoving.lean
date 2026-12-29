module

public import Pairing.PulseTurn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Winding panel cost from a finite set of covered strips -/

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
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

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
local notation "𝓩" => array T G V l₀ l₁
local notation "h₆" => InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}

variable (grid₀ : Spectral.Grid δ (side l))

namespace InteriorMove

open Filter

theorem movement [LinearOrder (Part T G V (Included D₁ G))]
    (g : h₆) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hy : 1024 ≤ Y) (hg : 𝓖) (hc : ∀ _ : D₁.idx, False)
    (hs : ∀ s ∈ G, (track T₀ s).card ≤ 4*L)
    (hR : ∀ s ∈ G, ∀ i ∈ track T₀ s, Wire.zIndex n i ∈ R)
    (hS : duration R (β*scale t U) ≤ H) (hK : V.card ≤ K) :
    Beacon.Moving δ t U μ β T 𝓩 L (panelPrice d₀ K (Fintype.card X) H Y) := by
  let _ : IsEmpty 𝓘 := ⟨fun j => hc j.val⟩
  have hv := g.volume (P := univ) (fun _ _ => mem_univ _) hR (show (univ : Finset X).card ≤ Fintype.card X from card_univ.le)
  have hq := g.no_slots hc
  refine ⟨g.use.build.tiled,g.use.alone,g.short hs,hq,?_,?_⟩
  · exact fun i => capped_block ht hβ hμ (tiny_step ht hu hβ hy hg) (hq i)
  have hk : V.card + Fintype.card 𝓘 ≤ K := by simpa using hK
  exact add_le_add (whole_charge ht hβ hu (dilate_spec ht hu) hv hS) (Nat.cast_le.mpr (g.count hk))

end InteriorMove

end Pulse
end AH.Census.Group
