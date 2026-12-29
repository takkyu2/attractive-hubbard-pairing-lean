module

public import Pairing.ShieldDates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every edited pin belongs to the support of the tied mask -/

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
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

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

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝔓" => insert i S

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑙" => rider 𝐄 ℓ 𝔽
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙝" => labels Y₇ π ρ 𝙜 r₁
local notation "𝙞" => Socket.extend 𝐄 𝙖 ℓ 𝙝
local notation "𝙟" => Beacon.fence (n := n) (I := I) 𝙞 k₀
local notation "𝙣" => changesIn I 𝐅 𝑐 𝙟
local notation "𝙥" => (fun x => ρ 𝙜 (π x) ≤ r₁)

omit [Fintype J] [Fintype J'] in
theorem mask_pin (hc : 𝐏) (hd : 𝙛) (a : 𝐵) (hw : singly w)
    (hi : i ∉ S) (hf : h₁₁) : 𝙣 := by
  intro j x p hp hh
  have hm := mem_insert_self i S
  have hn := changed (I := I) (T₀ := T) («F₀» := φ) (layer := 𝑙)
    («x₀» := x) («u₀» := j) hi ⟨p,hp,hh⟩
  have hu : Wire.zIndex n j ∈ S₁ ∪ S₂ := by
    by_contra ht
    rw [mem_union,not_or] at ht
    exact hn (((g.inserts hc hw hf).bits i hm).outside _ _ ht.1 ht.2)
  refine ite_eq_left ((𝐄).included 𝙖 ℓ 𝙝 (mem_product.mpr
    ⟨hd.pins _ hu,mem_filter.mpr ⟨mem_univ _,?_⟩⟩))
  have hs := g.spots hc hw hf hm
  rcases mem_union.mp hu with he|he
  · exact hs.1.kept (W := 𝙥) hc.geom.front he hn (a.early _ _ _ (hf.1 i hm))
  exact hs.2.kept (W := 𝙥) hc.geom.rear he hn (a.late _ _ _ (hf.1 i hm))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
