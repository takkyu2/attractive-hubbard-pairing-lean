module

public import Pairing.ScopeZone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary and inverse estimates using just the names with distinct states -/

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

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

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

local notation "𝘯" => GapScales (dt (side n)*(β*U/2)) 𝐘 L h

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

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛫" => Socket.links 𝐄 𝛪 univ
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛯" => spacetime δ t U μ β i₀ 𝛬

local notation "𝛷" => Socket.links C₀ 𝛪 univ
local notation "𝛿" => lines δ t U μ β 𝛬
local notation "𝜀" => Beacon.Gallery δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯

local notation "𝝖" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝝗" => Socket.links 𝐄 ℓ univ
local notation "𝝘" => Socket.links C₀ ℓ univ
local notation "𝝙" => g.parts 𝛪 f₁
local notation "𝝚" => joinMoves base₀ 𝝙 univ
local notation "𝝛" => joinMoves base₀ 𝔽 univ
local notation "𝝜" => g.frame 𝐄 φ ℓ f₀ univ
local notation "𝝞" => spacetime δ t U μ β i₀ 𝝜
local notation "𝝟" => (fun j => (𝛪 j,f₁ j))
local notation "𝝠" => (fun j => (ℓ j,f₀ j))
local notation "𝝣" => S₆.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝝤" => S₆.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝝥" => Beacon.fence (n := n) (I := I) 𝝣 k₀
local notation "𝝬" => (stock₀.filter fun s => ∃ i ∈ S₆, ρ (π (M.x i)) (π (Span.site s)) ≤ r₂)
local notation "𝝭" => spanOf stock₀ 𝝬 𝝚 𝛷

local notation "𝞐" => Included 𝛫 G
local notation "𝞑" => (fun i : 𝞐 => Ends.row 𝛷 (Subtype.val i))
local notation "𝞒" => (fun i : 𝞐 => Ends.col 𝛷 (Subtype.val i))
local notation "𝞓" => Pulse.trim G 𝝚
local notation "𝞔" => Pulse.array 𝛬 G 𝞓 𝞑 𝞒
local notation "𝞕" => origin 𝛿 𝞔
local notation "𝞖" => position 𝛿 𝞔
local notation "𝞗" => Included 𝝗 G
local notation "𝞘" => (fun i : 𝞗 => Ends.row 𝝘 (Subtype.val i))
local notation "𝞙" => (fun i : 𝞗 => Ends.col 𝝘 (Subtype.val i))
local notation "𝞚" => Pulse.trim G 𝝛
local notation "𝞛" => Pulse.array 𝝜 G 𝞚 𝞘 𝞙
local notation "𝞜" => lines δ t U μ β 𝝜
local notation "𝞝" => origin 𝞜 𝞛
local notation "𝞞" => position 𝞜 𝞛
local notation "𝞢" => Ends.valid 𝝗 𝝞

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 3400000 in
theorem scope_gallery (hc : 𝐏) (y : 𝙏) (a : 𝐵)
    (hg : 𝘯) (h₀ : 𝛭) (hm : (𝛯).det ≠ 0) (ho : (∀ z ∈ 𝝤, Beacon.LitAt δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯 z))
    (hw : singly w) (hf : 𝝖) (hd : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) (he : G = 𝝭) :
    (∀ z ∈ Beacon.zoneOf m k₀ 𝝤 𝞕 𝞖, ∃ i ∈ S₆, ρ (π (Prod.snd z)) (π (M.x i)) ≤ 𝙇+1) ∧ 𝞢 ∧ (∀ᶠ u in atTop, 𝜀 (Ends.put 𝝗 𝝞 u) 𝞕 𝞖 𝞝 𝞞 𝝥 𝝤) := by
  subst G
  have hv : 𝑉 := fun i => ⟨f₀ i,hf.1 i (mem_univ _)⟩
  have hs : singly (AH.Label.shut ι) := .inl rfl
  obtain ⟨h₁,h₂,ht⟩ := g.scope hc y a hd h₀ hf
  have ha := g.extract hc hs h₀ span_sub h₁
  have hb := g.extract hc hw hf span_sub h₂
  have hx := moved_hidden y.dates a hv hd
  have hu := g.scope_buffer (grid₀ := grid₀) (C₀ := C₀) (S₆ := S₆) (r' := r') (f₁ := f₁) y a
  have hr := g.scope_radius (S₆ := S₆) (r₂ := r₂) hc a h₀
  refine ⟨scope_zone a.dist ha.use.build hr,?_⟩
  exact InteriorMove.from_closed grid₀ ha hb y.dim hc.simple hc.hop hc.attr hc.temp y.nn y.one
    y.chem_eq y.strong y.root y.scale_eq y.lower y.upper y.stages y.step hg y.rare hm
    none_needed ht hu (g.scope_paint hc y.dates a hw hf h₀ hd) hx.1 hx.2
    (scope_surface hc y a ha.use.build ha.use.clock span_sub hr) ho (strips_le hc span_sub)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
