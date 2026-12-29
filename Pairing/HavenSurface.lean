module

public import Pairing.HavenWall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Location of the entire perimeter of a many-route window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "a₀" => M.a i l

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}
local notation "𝙱" => lines δ t U μ β T'
local notation "𝙴" => spacetime δ t U μ β i₀ T'

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))

local notation "𝝤" => S₆.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))

omit [Fintype J] [Fintype J'] in
theorem scope_surface (h : 𝐏) (yy : 𝙏) (a₀' : 𝐵)
    (hg : Assembly T' G V u₇ v₇) (hc : sameClock T T') (hin : G ⊆ stock₀)
    (ha : (∀ s ∈ G, ∃ j ∈ S₆, ρ (π (M.x j)) (π (Span.site s)) ≤ 𝙇)) :
    Beacon.perimeter m k₀ 𝙴 (origin 𝙱 (Pulse.array T' G V u₇ v₇))
      (position 𝙱 (Pulse.array T' G V u₇ v₇)) ⊆ 𝝤 := by
  have hm := a₀'.dist
  have hs := a₀'.step
  have ht := h.hop
  have hβ := h.temp
  have hμ := yy.small h
  have hu := yy.time
  have hl := yy.band
  have hp (i : Fin (side n)) (l : Index X I) (a : Part T' G V κ) (x y : X)
      (h : (i,x) ∈ foot I T' (Pulse.array T' G V u₇ v₇ a)) (hd : ρ (π x) (π y) ≤ 1) :
      𝙖 (gateSlot i l,y) ∈ 𝝤 := by
    obtain ⟨s,hs,hi,rfl⟩ := (foot_leg _ _ _).mp h
    have he := (hg.legs s).mp ⟨a,hs⟩
    obtain ⟨j,hj',hj⟩ := ha s he
    refine mem_biUnion.mpr ⟨j,hj',?_⟩
    refine mem_product.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,(hm.tri _ _ _).trans
      (Nat.add_le_add hj hd)⟩⟩
    rw [← hc.same_track] at hi
    have hb := hl i (hu s (hin he) i hi)
    change Beacon.bandOf m k₀ (gateSlot i l) ∈ Y₅
    simpa only [gateSlot,pinSlot,Beacon.bandOf,Beacon.stage_clock] using hb
  have hh := hg.tiled (M := 𝙱)
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  rcases (mem_filter.mp hv).2 with hh'|hh'
  · obtain ⟨_,i,l,a,_,rfl,hq⟩ := left_gate hh ht hβ hμ hh'
    exact hp i l a _ _ hq ((hm.symm _ _).le.trans (gate_near hm hs l))
  obtain ⟨_,i,l,a,_,rfl,hq⟩ := right_gate hh ht hβ hμ hh'
  exact hp i l a _ _ hq (gate_near hm hs l)

omit [Fintype J] [Fintype J'] in
theorem common_surface (h : 𝐏) (yy : 𝙏) (a₀' : 𝐵)
    (hg : Assembly T' stock₀ V u₇ v₇) (hc : sameClock T T') (ha : (∀ s ∈ stock₀, ∃ j, ρ (π (M.x j)) (π (Span.site s)) ≤ 𝙇)) :
    Beacon.perimeter m k₀ 𝙴 (origin 𝙱 (Pulse.array T' stock₀ V u₇ v₇))
      (position 𝙱 (Pulse.array T' stock₀ V u₇ v₇)) ⊆ 𝛣 := by
  refine scope_surface (S₆ := univ) h yy a₀' hg hc (Subset.refl _) ?_
  intro s hs
  obtain ⟨i,hi⟩ := ha s hs
  exact ⟨i,mem_univ _,hi⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
