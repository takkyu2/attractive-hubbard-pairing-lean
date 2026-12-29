module

public import Pairing.WindowMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coarse radius paid once for a common local inventory -/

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
local notation "a₁" => M.a' i l
local notation "x₀" => M.x i

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "𝓐" => written a₀ a₁ A A' δ T S₁ S₂ t β x₀ v
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}
local notation "𝒲" => spanOf stock₀ G 𝔸 𝖠

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ
local notation "𝑋" => (fun i => π (M.x i))
local notation "𝑅" => Socket.nearby C₀ Span.site ℓ π ρ 𝑋 r₁

omit [AddCommGroup X] [Fintype Y] in
theorem uses_port (k : (𝖠).idx)
    (hs : (Placed.move ((𝖠).row k) ((𝖠).col k)).leg s₀) :
    C₀.owns Span.site ℓ k.val s₀.site := by
  have hm := C₀.owners Span.site k.property
  rcases hs with rfl|rfl
  · exact hm.1
  exact hm.2

theorem span_radius (h : 𝐏) (a : 𝐵) (hv : 𝑉) (hw : singly w) (hf : 𝓓)
    (hs : G ⊆ stock₀) (hg : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) : (∀ s ∈ 𝒲, ρ o (π (Span.site s)) ≤ r₂ + (2*r₁+1)) := by
  have hn := near_ports h a hv
  intro s ha
  rcases (mem_filter.mp ha).2 with h₁|⟨q,hq,h₁,d,hd,h₂⟩
  · exact (hg _ h₁).trans (Nat.le_add_right ..)
  refine (a.dist.tri _ (π d.site) _).trans (Nat.add_le_add (hg _ hd) ?_)
  rcases hq with hq|⟨k,rfl⟩
  · have he := (g.inserts h hw hf).regions h.fix (trim_mem.mpr ⟨hq,d,hs hd,h₂⟩)
    exact (a.leg he.2 h₂ h₁).trans (Nat.le_add_left ..)
  exact (hn.width a.dist (uses_port k h₂) (uses_port k h₁)).trans (Nat.le_add_right ..)

theorem near_insert (h : 𝐏) (a : 𝐵) (hf : 𝓓) (hi : i ∈ S)
    (hq : q₃ ∈ 𝔽 i) (hd : q₃.leg s₀) : ρ (π (M.x i)) (π s₀.site) ≤ r₁ := by
  obtain ⟨_,_,ha,hb,he⟩ := (g.taken hf hi).segments_of
  rw [he] at hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨b,hb⟩ := ha.covers _ hq
    obtain ⟨k,_,hk⟩ := hb.place h.geom.front hd
    rw [hk]
    exact a.early _ _ _ (hf.1 i hi) k
  obtain ⟨b,hc⟩ := hb.covers _ hq
  obtain ⟨k,_,hk⟩ := hc.place h.geom.rear hd
  rw [hk]
  exact a.late _ _ _ (hf.1 i hi) k

omit [Fintype ι] [Fintype Y] in
theorem BoundedRoutes.size (a : 𝐵) (hv : M.weight i l v ≠ 0) (hw : 𝓐 V) : V.card ≤ N := by
  obtain ⟨_,_,⟨_,_,_,_,h₁,_,rfl⟩,⟨_,_,_,_,h₂,_,rfl⟩,rfl⟩ := hw
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ,card_univ,steps_card,steps_card]
  exact a.count _ _ _ hv

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
