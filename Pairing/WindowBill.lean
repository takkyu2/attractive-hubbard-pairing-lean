module

public import Pairing.WindowCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of a local inventory from a background move cap per site -/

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
local notation "𝑮" => (univ.filter fun y => ρ o (π y) ≤ r₂)

local notation "𝑯" => (univ.filter fun y => ρ o (π y) ≤ r₂+r₁)
local notation "𝑲" => (fun x => base₀.filter (fun q => ∃ s, Placed.leg s q ∧ Span.site s = x))

omit [AddCommGroup X] in
theorem bound_background (hg : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) (hp : (∀ x ∈ 𝑮, (𝑲 x).card ≤ r₃)) :
    (𝒷).card ≤ (𝑮).card*r₃ := by
  have hd : 𝒷 ⊆ (𝑮).biUnion 𝑲 := by
    intro q hq
    obtain ⟨h,s,hs,hh⟩ := trim_mem.mp hq
    exact mem_biUnion.mpr ⟨s.site,mem_filter.mpr ⟨mem_univ _,hg s hs⟩,
      mem_filter.mpr ⟨h,s,hh,rfl⟩⟩
  exact (card_le_card hd).trans (card_biUnion_le.trans ((sum_le_sum hp).trans
    (by rw [sum_const,smul_eq_mul])))

theorem bound (h : 𝐏) (a : 𝐵) (hv : 𝑉) (hf : 𝓓) (hs : G ⊆ stock₀)
    (hg : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) (hp : (∀ x ∈ 𝑮, (𝑲 x).card ≤ r₃)) (ha : (𝑯).card ≤ r₄) :
    (𝒱).card + Fintype.card 𝒾 ≤ r₄*r₃ + r₄*N + r₄ := by
  have hk : (𝑨).card ≤ r₄ := (bound_names h).trans ha
  have h₁ : 𝑮 ⊆ 𝑯 := by
    intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,hl.trans (Nat.le_add_right ..)⟩
  exact Nat.add_le_add ((g.bound_parts h a hf hg).trans
    (Nat.add_le_add ((bound_background hg hp).trans
      (Nat.mul_le_mul_right _ ((card_le_card h₁).trans ha))) (Nat.mul_le_mul_right _ hk)))
    ((bound_ports h a hv hs hg).trans hk)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
