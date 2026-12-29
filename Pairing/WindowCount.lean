module

public import Pairing.WindowRadii
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local cardinality of inserted ordinary moves and unfinished names -/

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

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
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
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}
local notation "𝒱" => Pulse.trim G 𝔸
local notation "𝒷" => Pulse.trim G base₀
local notation "𝒾" => Included 𝐓 G

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ
local notation "𝑨" => (univ.filter fun j => ρ o (π (M.x j)) ≤ r₂+r₁)
local notation "𝑪" => (filter (fun j => ρ o (π (M.x j)) ≤ r₂+r₁) S)

local notation "𝑯" => (univ.filter fun y => ρ o (π y) ≤ r₂+r₁)

theorem bound_names (h : 𝐏) : (𝑨).card ≤ (𝑯).card := by
  exact card_le_card_of_injOn M.x
    (fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) h.geom.x.injOn

theorem bound_ports (h : 𝐏) (a : 𝐵) (hv : 𝑉) (hs : G ⊆ stock₀) (hg : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) :
    Fintype.card 𝒾 ≤ (𝑨).card := by
  have hn := near_ports h a hv
  rw [← card_univ]
  refine card_le_card_of_injOn (fun k : 𝒾 => k.val.val) ?_
    (fun _ _ _ _ he => Subtype.ext (Subtype.ext he))
  intro k _
  have hh := (h.geom.shows.ends (Z := S) («ℓ» := ℓ) k.val).2
  have hc := (hh.iff (fun _ he => h.fix.gaps _ (hs he))).mp k.property
  refine mem_filter.mpr ⟨mem_univ _,(a.dist.tri _ (π ((𝖠).col k.val).site) _).trans
    (Nat.add_le_add (hg _ hc) ?_)⟩
  rw [a.dist.symm]
  exact hn k.val.val _ (C₀.owners Span.site k.val.property).2

theorem bound_parts (h : 𝐏) (a : 𝐵) (hf : 𝓓) (hg : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) :
    (𝒱).card ≤ (𝒷).card + (𝑨).card*N := by
  have hd : 𝒱 ⊆ 𝒷 ∪ (𝑪).biUnion 𝔽 := by
    intro q hq
    obtain ⟨hq,s,hs,hh⟩ := trim_mem.mp hq
    rcases mem_union.mp hq with hb|hp
    · exact mem_union.mpr (.inl (trim_mem.mpr ⟨hb,s,hs,hh⟩))
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hp
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,ha⟩))
    rw [← a.dist.symm (π (M.x j)) o]
    exact (a.dist.tri _ (π s.site) _).trans (by
      rw [add_comm r₂,a.dist.symm _ o]
      exact Nat.add_le_add (g.near_insert h a hf hj ha hh) (hg s hs))
  have hc : 𝑪 ⊆ 𝑨 := fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  refine (card_le_card hd).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum fun j hj =>
    a.size (hf.1 j (mem_filter.mp hj).1) (g.taken hf (mem_filter.mp hj).1)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card hc)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
