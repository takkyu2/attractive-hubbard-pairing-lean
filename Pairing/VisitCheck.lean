module

public import Pairing.VisitSurvey
public import Pairing.VisitTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Deriving partial-recording checks from the original assignment -/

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
local notation "𝑋" => (fun i => π (M.x i))

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑡" => (fun j => Prod.fst (Prod.snd (Sigma.fst (f₀ j))))
local notation "𝑎" => (fun j => Prod.fst (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑏" => (fun j => Prod.snd (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑙" => rider 𝐄 ℓ 𝔽
local notation "𝑟" => Viewing (Dial.e (M.a i (ℓ i))) δ T φ S₁ A π ρ 𝑋 r₁ N K L R t U β M.ν η E (M.x i) (𝑎 i)
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E

local notation "𝑟₀" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝑟₁" => g.frame 𝐄 φ ℓ f₀ univ

set_option maxHeartbeats 1600000 in
theorem checked (h : 𝐏) (hw : singly w) (hf : 𝑟₀) (he : 𝑟₁ = T)
    (a : 𝐵) (hs : Samples T A φ M.z) (hs' : Samples T A' φ M.z')
    (ht : ∀ b, M.u b = duration (A b).indices (β*scale t U))
    (ht' : ∀ b, M.u' b = duration (A' b).indices (β*scale t U))
    (hb : ∀ i l v, M.weight i l v ≠ 0 →
      Surveyed (M.a i l).e δ T S₁ A π ρ 𝑋 r₁ N K L R t U β M.ν η E (M.x i) v.1.2.2.1)
    (hc : ∀ i l v, M.weight i l v ≠ 0 →
      Surveyed (M.a' i l).e δ T S₂ A' π ρ 𝑋 r₁ N K L R t U β M.ν η E v.1.2.1 v.1.2.2.2)
    (hg : ∀ i l v, M.weight i l v ≠ 0 → M.graded η N i l v) : 𝑤 := by
  have hp := paint_pins (g.admissible h hw hf).clear.bits
  change Pulse.pinned I 𝑟₁ (overlay φ 𝑙 univ) at hp
  rw [he] at hp
  refine ⟨a,hs,hs',ht,ht',?_,?_,hg⟩
  · intro i l v hv
    exact (hb i l v hv).view (α := M.x) (words := 𝑎) a.dist
      (fun _ hj => (g.spots h hw hf hj).1)
      (fun j hj => a.early _ _ _ (hf.1 j hj))
      (fun j hj => (Nat.le_add_right ..).trans (a.count _ _ _ (hf.1 j hj))) hp
  · intro i l v hv
    exact (hc i l v hv).view (α := 𝑡) (words := 𝑏) a.dist
      (fun _ hj => (g.spots h hw hf hj).2)
      (fun j hj => a.late _ _ _ (hf.1 j hj))
      (fun j hj => (Nat.le_add_left ..).trans (a.count _ _ _ (hf.1 j hj))) hp

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
