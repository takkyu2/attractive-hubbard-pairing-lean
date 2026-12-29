module

public import Pairing.WindowPair
public import Pairing.SocketReach
public import Pairing.SocketLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coarse geometry of all paths and all unused entrance, exit and central ports -/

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
local notation "𝑉" => Socket.viable M.weight ℓ
local notation "𝑋" => (fun i => π (M.x i))
local notation "𝑅" => Socket.nearby C₀ Span.site ℓ π ρ 𝑋 r₁

structure BoundedRoutes (M : Table δ A A' ι Y J J') (π : X → Ω) (ρ : Ω → Ω → ℕ)
    (r N : ℕ) : Prop where
  dist : Veil.Measure ρ
  step : ∀ x y, nextTo δ x y → ρ (π x) (π y) ≤ 1
  early : ∀ i l v, M.weight i l v ≠ 0 →
    ∀ k, ρ (π (M.x i)) (π (site δ (first A) (M.x i) v.1.2.2.1 k)) ≤ r
  late : ∀ i l v, M.weight i l v ≠ 0 →
    ∀ k, ρ (π (M.x i)) (π (site δ (first A') v.1.2.1 v.1.2.2.2 k)) ≤ r
  endpt : ∀ i l v, M.weight i l v ≠ 0 → ρ (π (M.x i)) (π (M.y l.y)) ≤ r
  pins : ∀ i l v, M.weight i l v ≠ 0 → ∀ b, l.s = some b →
    ρ (π (M.x i)) (π (M.mid b)) ≤ r ∧ ρ (π (M.x i)) (π (M.mid (!b))) ≤ r
  count : ∀ i l v, M.weight i l v ≠ 0 → jumps univ v.1.2.2.1 + jumps univ v.1.2.2.2 ≤ N

local notation "𝐵" => BoundedRoutes M π ρ r₁ N

theorem near_ports (h : 𝐏) (a₀' : 𝐵) (hv : 𝑉) : 𝑅 := by
  apply Socket.near_of a₀'.dist
  · intro i
    exact congrArg π (holds_iff.mp (h.geom.shows.early i).2).1
  · intro i
    obtain ⟨v,hw⟩ := hv i
    rw [(holds_iff.mp (h.geom.shows.late _).2).1,a₀'.dist.symm]
    exact a₀'.endpt _ _ _ hw
  intro i z hz
  obtain ⟨v,hw⟩ := hv i
  rw [(holds_iff.mp (h.geom.shows.gain z).2).1,(holds_iff.mp (h.geom.shows.loss z).2).1]
  exact (a₀'.pins _ _ _ hw z hz).symm

omit [Fintype ι] [Fintype Y] in
theorem BoundedRoutes.leg (a₀' : 𝐵) (he : nextTo δ q₃.upper.site q₃.lower.site)
    (h₁ : q₃.leg s₀) (h₂ : q₃.leg s₁) : ρ (π s₀.site) (π s₁.site) ≤ 1 := by
  have ha := a₀'.step _ _ he
  cases q₃ <;> simp only [Placed.leg,Placed.upper,Placed.lower] at h₁ h₂ ha
  · subst s₀; subst s₁; rw [a₀'.dist.self]; exact Nat.zero_le _
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · rw [a₀'.dist.self]; exact Nat.zero_le _
  · exact ha
  · rwa [a₀'.dist.symm]
  rw [a₀'.dist.self]; exact Nat.zero_le _

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
