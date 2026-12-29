module

public import Pairing.ShieldRoute
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common collar for the old and new configuration, including the time shortcut -/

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
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂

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
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙗" => Beacon.bandOf (N := side n) (a := Sweep.width X I) m k₀
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙝" => labels Y₇ π ρ 𝙜 r₁
local notation "𝙞" => Socket.extend 𝐄 𝙖 ℓ 𝙝

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

local notation "𝔲" => (stock₀.filter fun s => ρ 𝙜 (π (Span.site s)) ≤ r₂)
local notation "𝔳" => spanOf stock₀ 𝔲 𝔸 𝖠


omit [Fintype X] in
theorem time_buffer (hp : (∀ b, Prod.fst (p₀ b) ∈ Y₇)) (hz : z₁.1 ∈ Y₇) (h : 𝘉 z₀ z₁ < 4096) :
    ∃ v ∈ Y₇, rad (z₀.1-v) < 4096 := by
  rw [Veil.route,min_lt_iff] at h
  rcases h with he|he
  · exact ⟨_,hz,lt_of_le_of_lt (Nat.le_add_left ..) he⟩
  have hn : Veil.port 𝘈 p₀ z₀ < 4096 := lt_of_le_of_lt (Nat.le_add_right ..) he
  rw [Veil.port,min_lt_iff] at hn
  rcases hn with hn|hn
  · exact ⟨_,hp false,lt_of_le_of_lt (Nat.le_add_left ..) hn⟩
  exact ⟨_,hp true,lt_of_le_of_lt (Nat.le_add_left ..) hn⟩

omit [Fintype J] [Fintype J'] [Fintype Y] in
theorem buffer (hd : 𝙛) (a : 𝐵) (hv : 𝑉)
    (hp : (∀ b, ρ (π (Prod.snd (p₀ b))) (π (Prod.snd (p₀ (!b)))) = 0)) (ht : (∀ b, Prod.fst (p₀ b) ∈ Y₇)) (hr : r₁ + 2*r₁ + 4096 ≤ r₂)
    (hc : (∀ u : Node X I (side n), ρ 𝙜 (π u.2) ≤ r₂ → (∃ v ∈ Y₇, rad (𝙗 u.1 - v) < 4096) → Pulse.through stock₀ u)) : (∀ u, ∀ z ∈ 𝙞, 𝘉 (𝙖 u) z < 4096 → Pulse.through 𝔳 u) := by
  intro u z hz hu
  have hh := mask_radius hd a hv (i := i) z hz
  have hs : ρ 𝙜 (π u.2) ≤ r₂ := by
    have hm := contracted (grid₀ := grid₀) a.dist a.step hp (𝙖 u) z
    have hx : ρ (π z.2) (π u.2) ≤ 4096 :=
      (a.dist.symm _ _).le.trans (hm.trans hu.le)
    exact (a.dist.tri _ _ _).trans ((Nat.add_le_add hh.2 hx).trans hr)
  have he : Pulse.through stock₀ u := hc u hs (time_buffer ht hh.1 hu)
  refine through_sub he ?_
  intro s h₀ h₁
  exact span_base (G := 𝔲) (filter_subset ..) (mem_filter.mpr ⟨h₀,by rw [h₁]; exact hs⟩)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
