module

public import Pairing.VisitBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Field data for two full time bands and every active subset -/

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
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀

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

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑡" => (fun j => Prod.fst (Prod.snd (Sigma.fst (f₀ j))))
local notation "𝑎" => (fun j => Prod.fst (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑏" => (fun j => Prod.snd (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑙" => rider 𝐄 ℓ 𝔽
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓
local notation "𝑒" => Watch T A (𝑙 j) δ (M.x j) (𝑎 j)
local notation "𝑓" => Watch T A' (𝑙 j) δ (𝑡 j) (𝑏 j)

structure CheckedFields (M : Table δ A A' ι Y J J') (T : Record X (side n))
    (S₁ S₂ : Finset (Coord n)) (φ : Node X I (side n) → ℝ)
    (π : X → Ω) (ρ : Ω → Ω → ℕ) (r₁ N K L R : ℕ) (t U β η E : ℝ) : Prop where
  bounds : BoundedRoutes M π ρ r₁ N
  samples : Samples T A φ M.z
  samples' : Samples T A' φ M.z'
  times : ∀ b, M.u b = duration (A b).indices (β*scale t U)
  times' : ∀ b, M.u' b = duration (A' b).indices (β*scale t U)
  early : ∀ i l v, M.weight i l v ≠ 0 →
    Viewing (M.a i l).e δ T φ S₁ A π ρ (fun i => π (M.x i)) r₁ N K L R t U β M.ν η E
      (M.x i) v.1.2.2.1
  late : ∀ i l v, M.weight i l v ≠ 0 →
    Viewing (M.a' i l).e δ T φ S₂ A' π ρ (fun i => π (M.x i)) r₁ N K L R t U β M.ν η E
      v.1.2.1 v.1.2.2.2
  grades : ∀ i l v, M.weight i l v ≠ 0 → M.graded η N i l v

omit [Fintype J] [Fintype J'] in
theorem spots (h : 𝐏) (hw : singly w) (hf : 𝓓) (hj : j ∈ S) : 𝑒 ∧ 𝑓 :=
  (g.taken hf hj).watch ((g.inserts h hw hf).bits j hj) h.geom.front h.geom.rear

local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E

theorem location_bound (h : 𝐏) (a : 𝑤) (hw : singly w) (hi : i ∉ S) (hf : h₁₁) :
    (∃ P : Finset X, P.card ≤ R+R ∧ Photo.localized δ 𝐅 𝑐 (S₁ ∪ S₂) P) := by
  have h₁ := mem_insert_self i S
  have hv := hf.1 i h₁
  obtain ⟨P₁,hp,ha⟩ := (a.early _ _ _ hv).cover
  obtain ⟨P₂,hq,hb⟩ := (a.late _ _ _ hv).cover
  have hs := g.spots h hw hf h₁
  refine ⟨P₁ ∪ P₂,(card_union_le ..).trans (Nat.add_le_add hp hq),?_⟩
  exact ((g.inserts h hw hf).bits i h₁).localized hs.1 hs.2 h.geom.front h.geom.rear hi
    (fun k y he => mem_union.mpr (.inl (ha k y he))) (fun k y he => mem_union.mpr (.inr (hb k y he)))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
