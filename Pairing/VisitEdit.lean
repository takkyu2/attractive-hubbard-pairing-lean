module

public import Pairing.VisitField
public import Pairing.PulseEarn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical single-insertion price for a closed local inventory -/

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
local notation "a₁" => M.a' i l

variable [Fintype ι] [Fintype Y]
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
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
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}
local notation "𝒱" => Pulse.trim G 𝔸
local notation "𝒾" => Included 𝐓 G
local notation "𝒶" => (fun q : 𝒾 => Ends.row 𝖠 (Subtype.val q))
local notation "𝒸" => (fun q : 𝒾 => Ends.col 𝖠 (Subtype.val q))
local notation "𝒞" => ClosedHere G 𝔸 𝐓

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝔓" => insert i S
local notation "𝔊" => joinMoves base₀ 𝔽 𝔓
local notation "𝔉" => Socket.links C₀ ℓ 𝔓
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓
local notation "𝔍" => ClosedHere G 𝔊 𝔑

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓
local notation "𝑞" => binError (Fintype.card I) R K E η
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
local notation "𝑧" => chem (Fintype.card I) t U M.ν

local notation "𝘢" => Included 𝔑 G
local notation "𝘣" => (fun k : 𝘢 => Ends.row 𝔉 (Subtype.val k))
local notation "𝘤" => (fun k : 𝘢 => Ends.col 𝔉 (Subtype.val k))
local notation "𝘥" => Pulse.trim G 𝔊
local notation "𝘦" => Pulse.array 𝐅 G 𝒱 𝒶 𝒸
local notation "𝘧" => Pulse.array 𝑐 G 𝘥 𝘣 𝘤
local notation "𝘨" => lines δ t U μ β 𝐅
local notation "𝘩" => lines δ t U μ β 𝑐
local notation "𝘫" => Photo.Matched δ 𝐅 𝑐 𝘨 𝘩 𝘦 𝘧 L
local notation "𝘬" => Pulse.massCost δ t U μ β 𝐅 𝘦 𝒱
local notation "𝘮" => Pulse.massCost δ t U μ β 𝑐 𝘧 𝘥
local notation "𝘯" => GapScales (dt (side n)*(β*U/2)) 𝐘 L h
local notation "𝘱" => (E₁ + Photo.cost (R+R) 𝐘 + 2*𝑞 + 2*𝑞 + N*(12*η))
local notation "𝘲" => Roll.change W₁ i S

set_option maxHeartbeats 1800000 in
theorem edit_cost (hc : 𝐏) (a : 𝑤) (hw : singly w) (hi : i ∉ S) (hf : h₁₁)
    (hμ : μ = 𝑧) (hm : |μ+U/2| ≤ t) (he : 12*η ≤ 1) (hgap : 𝘯)
    (hs : G ⊆ stock₀) (hl : 𝒞) (hr : 𝔍) (hp : packIn G (𝔽 i))
    (ha : 𝘫) (hq : |l₂ - l₁ - (𝘮 - 𝘬)| ≤ E₁) :
    |l₂ - l₁ - 𝘲| ≤ 𝘱 := by
  obtain ⟨P₁,hp₁,hp₂⟩ := g.location_bound hc a hw hi hf
  have ha₁ := g.field_left hc a hw hi hf ha hμ
  have ha₂ := g.field_right hc a hw hi hf ha hμ
  have hg := a.grades _ _ _ (hf.1 i (mem_insert_self ..))
  have h₁ := g.extract hc hw (hf.sub (subset_insert i S)) hs hl
  have h₂ := g.extract hc hw hf hs hr
  have hk := (g.admissible hc hw hf).disjoint
  have ht : Pulse.trim G (𝔽 i) = 𝔽 i :=
    trim_whole (fun q hq => ⟨_,hp _ hq _ q.leg_lower,q.leg_lower⟩)
  exact M.recorded_price hc.simple hc.near hc.fine he hw hi hf hg ha ha₁ ha₂ hp₂ hp₁
    hc.geom.disjoint hc.hop hc.attr hc.temp hm hgap h₁.use.build h₂.use.build
    trim_join trim_join hk.trimmed ((g.taken hf (mem_insert_self ..)).transport h₁.use.clock) ht hq

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
