module

public import Pairing.VisitTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Static charges on both sides of a possible jump in a partial recording -/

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
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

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
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝔓" => insert i S

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝑋" => (fun i => π (M.x i))

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑡" => (fun j => Prod.fst (Prod.snd (Sigma.fst (f₀ j))))
local notation "𝑎" => (fun j => Prod.fst (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑏" => (fun j => Prod.snd (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓
local notation "𝑝" => Photo.Matched δ 𝐅 𝑐 H₀ H₁ blocks blocks' L
local notation "𝑛" => Photo.film δ 𝐅 𝑐 blocks blocks'
local notation "𝑞" => binError (Fintype.card I) R K E η
local notation "𝑥" => Field.cost δ M.ν M.u M.z (M.early f₀) i S
local notation "𝑦" => Field.cost δ M.ν M.u' M.z' (M.late f₀) i S
local notation "𝑟" => Viewing (Dial.e (M.a i (ℓ i))) δ T φ S₁ A π ρ 𝑋 r₁ N K L R t U β M.ν η E (M.x i) (𝑎 i)
local notation "𝑠" => Viewing (Dial.e (M.a' i (ℓ i))) δ T φ S₂ A' π ρ 𝑋 r₁ N K L R t U β M.ν η E (𝑡 i) (𝑏 i)
local notation "𝑢" => Photo.Estimate δ 𝐅 𝑐 L 𝑛 S₁ t U μ β 𝑥 (2*𝑞)
local notation "𝑣" => Photo.Estimate δ 𝐅 𝑐 L 𝑛 S₂ t U μ β 𝑦 (2*𝑞)
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
local notation "𝑧" => chem (Fintype.card I) t U M.ν

set_option maxHeartbeats 1100000 in
theorem field_left (h : 𝐏) (a : 𝑤) (hw : singly w) (hi : i ∉ S) (hf : h₁₁)
    (hm : 𝑝) (hμ : μ = 𝑧) : 𝑢 := by
  have ht : 𝑟 := a.early _ _ _ (hf.1 i (mem_insert_self ..))
  rw [hμ]
  exact ht.price (α := M.x) (words := 𝑎) a.bounds.dist (g.admissible h hw hf).clear
    (fun _ hj => (g.spots h hw hf hj).1)
    (fun j hj => a.bounds.early _ _ _ (hf.1 j hj))
    (fun j hj => (Nat.le_add_right ..).trans (a.bounds.count _ _ _ (hf.1 j hj)))
    a.samples hm hi a.times

set_option maxHeartbeats 1100000 in
theorem field_right (h : 𝐏) (a : 𝑤) (hw : singly w) (hi : i ∉ S) (hf : h₁₁)
    (hm : 𝑝) (hμ : μ = 𝑧) : 𝑣 := by
  have ht : 𝑠 := a.late _ _ _ (hf.1 i (mem_insert_self ..))
  rw [hμ]
  exact ht.price (α := 𝑡) (words := 𝑏) a.bounds.dist (g.admissible h hw hf).clear
    (fun _ hj => (g.spots h hw hf hj).2)
    (fun j hj => a.bounds.late _ _ _ (hf.1 j hj))
    (fun j hj => (Nat.le_add_left ..).trans (a.bounds.count _ _ _ (hf.1 j hj)))
    a.samples' hm hi a.times'

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
