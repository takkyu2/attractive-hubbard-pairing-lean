module

public import Pairing.HavenSwitch
public import Pairing.HavenSurface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint control of every entry of the inverse for a partial painting -/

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
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

local notation "𝗑" => Pulse.trim stock₀ 𝔸

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S
local notation "𝐇" => Included 𝐓 stock₀
local notation "𝐐" => (fun i : 𝐇 => Ends.col 𝖠 (Subtype.val i))
local notation "𝐑" => (fun i : 𝐇 => Ends.row 𝖠 (Subtype.val i))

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

local notation "𝘨" => lines δ t U μ β 𝐅
local notation "𝘯" => GapScales (dt (side n)*(β*U/2)) 𝐘 L h
local notation "𝘳" => spacetime δ t U μ β i₀ 𝐅

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙑" => Ends.valid 𝐓 𝘳

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛢" => univ.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝛤" => Beacon.fence (n := n) (I := I) 𝛢 k₀
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛫" => Socket.links 𝐄 𝛪 univ
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛯" => spacetime δ t U μ β i₀ 𝛬

local notation "𝛷" => Socket.links C₀ 𝛪 univ
local notation "𝛸" => Included 𝛫 stock₀
local notation "𝛹" => (fun i : 𝛸 => Ends.row 𝛷 (Subtype.val i))
local notation "𝛺" => (fun i : 𝛸 => Ends.col 𝛷 (Subtype.val i))
local notation "𝛼" => Pulse.trim stock₀ (joinMoves base₀ (g.parts 𝛪 f₁) univ)
local notation "𝛽" => Pulse.array 𝛬 stock₀ 𝛼 𝛹 𝛺
local notation "𝛾" => Pulse.array 𝐅 stock₀ 𝗑 𝐑 𝐐
local notation "𝛿" => lines δ t U μ β 𝛬
local notation "𝜀" => Beacon.Gallery δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯
local notation "𝜁" => origin 𝛿 𝛽
local notation "𝜂" => position 𝛿 𝛽
local notation "𝜃" => origin 𝘨 𝛾
local notation "𝜄" => position 𝘨 𝛾

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 2400000 in
theorem gallery (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hr : (∀ s ∈ stock₀, ∃ j, ρ (π (M.x j)) (π (Span.site s)) ≤ 𝙇))
    (hg : 𝘯) (h₀ : 𝛭) (hm : (𝛯).det ≠ 0) (ho : (∀ z ∈ 𝛣, Beacon.LitAt δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯 z))
    (hw : singly w) (hv : 𝑉) (hf : 𝓓) :
    𝙑 ∧ (∀ᶠ u in atTop, 𝜀 (Ends.put 𝐓 𝘳 u) 𝜁 𝜂 𝜃 𝜄 𝛤 𝛣) := by
  have hs : singly (AH.Label.shut ι) := .inl rfl
  have h₁ := g.inserted hc hs h₀
  have h₂ := g.inserted hc hw hf
  have hx := links_hidden (S := S) y.dates a hv
  have hb := common_buffer (grid₀ := grid₀) y a
  exact InteriorMove.from_closed grid₀ h₁ h₂ y.dim hc.simple hc.hop hc.attr hc.temp y.nn y.one
    y.chem_eq y.strong y.root y.scale_eq y.lower y.upper y.stages y.step hg y.rare hm
    none_needed (columns_known hc) hb (g.common_change hc y.dates a hw hf h₀) hx.1 hx.2
    (common_surface hc y a h₁.use.build h₁.use.clock hr) ho (strips_le hc (Subset.refl _))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
