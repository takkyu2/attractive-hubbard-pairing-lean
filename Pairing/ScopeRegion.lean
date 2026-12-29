module

public import Pairing.ScopePorts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The old intervals and the new links have a common closed subsystem -/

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
local notation "ℓ" => line r w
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
local notation "𝔽" => g.parts ℓ f₀

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛫" => Socket.links 𝐄 𝛪 univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ

local notation "𝛷" => Socket.links C₀ 𝛪 univ

local notation "𝝖" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝝗" => Socket.links 𝐄 ℓ univ
local notation "𝝘" => Socket.links C₀ ℓ univ
local notation "𝝙" => g.parts 𝛪 f₁
local notation "𝝚" => joinMoves base₀ 𝝙 univ
local notation "𝝛" => joinMoves base₀ 𝔽 univ
local notation "𝝟" => (fun j => (𝛪 j,f₁ j))
local notation "𝝠" => (fun j => (ℓ j,f₀ j))
local notation "𝝬" => (stock₀.filter fun s => ∃ i ∈ S₆, ρ (π (M.x i)) (π (Span.site s)) ≤ r₂)
local notation "𝝭" => spanOf stock₀ 𝝬 𝝚 𝛷
local notation "𝝴" => ClosedHere 𝝭 𝝚 𝛫
local notation "𝝵" => ClosedHere 𝝭 𝝛 𝝗

omit [Fintype J] [Fintype J']

theorem scope_links (hc : 𝐏) (a : 𝐵) (hv : 𝑉) (hd : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) (hr : r₁ ≤ r₂) : (∀ z, (𝝘).row z ∈ 𝝬 ∧ (𝝘).col z ∈ 𝝬) := by
  intro z
  have hi := moved_port hd z
  have he : ∀ s, C₀.owns id ℓ z.val s → s ∈ 𝝬 := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (core_ports hc a hv hr s hs)
    exact mem_filter.mpr ⟨h₁,z.val,hi,h₂⟩
  exact ⟨he _ (C₀.owners id z.property).1,he _ (C₀.owners id z.property).2⟩

theorem scope_cover (hc : 𝐏) (a : 𝐵) (hv : 𝑉) (hd : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) (hr : r₁ ≤ r₂)
    (hs : G ⊆ stock₀) (he : 𝝬 ⊆ G) : (∀ z, Ends.col 𝝗 z ∈ covered G) := by
  intro z
  have hm := (hc.geom.shows.ends (Z := univ) («ℓ» := ℓ) z).2
  exact (hm.iff fun _ ha => hc.fix.gaps _ (hs ha)).mpr (he (scope_links hc a hv hd hr z).2)

theorem scope_keep (hc : 𝐏) (a : 𝐵) (hd : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) (hr : r₁ ≤ r₂) (hf : 𝝖)
    (he : 𝝬 ⊆ G) (hk : retained G 𝝚) : retained G 𝝛 := by
  intro q hq s hs ha v hh
  rcases mem_union.mp hq with h|h
  · exact hk q (mem_union.mpr (.inl h)) _ hs ha _ hh
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  by_cases hz : j ∈ S₆
  · exact he (mem_filter.mpr ⟨g.packed hc hf j hj q h v hh,j,hz,
      (g.near_insert hc a hf hj h hh).trans hr⟩)
  have hi := Prod.mk.inj (hd j hz)
  have hu : q ∈ 𝝙 j := by simpa only [parts,hi.1,hi.2] using h
  exact hk q (mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,hj,hu⟩))) _ hs ha _ hh

theorem scope (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hd : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) (h₀ : 𝛭) (hf : 𝝖) :
    𝝴 ∧ 𝝵 ∧ (∀ z, Ends.col 𝝗 z ∈ covered 𝝭) := by
  have hr : r₁ ≤ r₂ := by have := y.depth; omega
  have hv : 𝑉 := fun i => ⟨f₀ i,hf.1 i (mem_univ _)⟩
  have he : 𝝬 ⊆ 𝝭 := span_base (filter_subset ..)
  have hk := g.whole hc (.inl rfl) h₀
  have hm := span_keep (G := 𝝬) hk
  refine ⟨g.closed_of hc span_sub y.idle hm (span_link hk),?_,
    scope_cover hc a hv hd hr span_sub he⟩
  refine g.closed_of hc span_sub y.idle (g.scope_keep hc a hd hr hf he hm) ?_
  intro z
  have hz := scope_links hc a hv hd hr z
  exact iff_of_true (he hz.1) (he hz.2)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
