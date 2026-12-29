module

public import Pairing.ShieldSide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mixed log determinant estimate for two separated names -/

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
local notation "ℓ₁" => line r' w'

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔽₁" => g.parts ℓ₁ f₁
local notation "𝔹" => joinMoves base₀ 𝔽₁ S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖡" => Socket.links C₀ ℓ₁ S
local notation "𝖧" => Assembly T' stock₀ 𝔹 (Ends.row 𝖡) (Ends.col 𝖡)

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐘" => dilate t U
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝔓" => insert i S
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓

local notation "𝘳" => spacetime δ t U μ β i₀ 𝐅
local notation "𝘴" => spacetime δ t U μ β i₀ 𝑐
local notation "𝘵" => Real.log (Ends.value 𝐓 𝘳)
local notation "𝘶" => Real.log (Ends.value 𝔑 𝘴)

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙜" => (π (M.x i))

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙑" => Ends.valid 𝐓 𝘳
local notation "𝙒" => Ends.valid 𝔑 𝘴


variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}
local notation "𝚐" => (insert j S)
local notation "𝚑" => (insert i 𝚐)
local notation "𝚒" => Socket.links 𝐄 ℓ 𝚐
local notation "𝚓" => Socket.links 𝐄 ℓ 𝚑
local notation "𝚔" => g.frame 𝐄 φ ℓ f₀ 𝚐
local notation "𝚕" => g.frame 𝐄 φ ℓ f₀ 𝚑
local notation "𝚖" => spacetime δ t U μ β i₀ 𝚔
local notation "𝚗" => spacetime δ t U μ β i₀ 𝚕
local notation "𝚘" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ 𝚑
local notation "𝚙" => Ends.valid 𝚒 𝚖
local notation "𝚚" => Ends.valid 𝚓 𝚗

variable {d₇ d₈ : ℕ}
local notation "𝚛" => (π (M.x j))
local notation "𝚜" => labels Y₅ π ρ 𝚛 (𝙇+1)
local notation "𝚠" => (ρ 𝙜 𝚛)
local notation "𝚡" => Real.log (Ends.value 𝚓 𝚗)
local notation "𝚢" => Real.log (Ends.value 𝚒 𝚖)

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 3900000 in
theorem crossed (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hv : 𝑉) (hw : singly w)
    (hne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (hf : 𝚘) (hd : 𝙇+1 + d₇ + (𝙇+1) < 𝚠)
    (hm : 𝙑) (hm₁ : 𝙒) (hm₂ : 𝚙) (hm₃ : 𝚚) (ho : (∀ᶠ u in atTop, ∀ z ∈ 𝙉, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) (ho' : (∀ᶠ u in atTop, ∀ z ∈ 𝚜, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) :
    |𝚡 - 𝘶 - 𝚢 + 𝘵| ≤ 1/𝐘^800/b₇^(d₇+1) := by
  have hf' : Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert j 𝔓) := by
    rwa [insert_comm]
  obtain ⟨ha,hb,hc₀⟩ := g.side_view hc y a hv hw hi (hf'.sub (subset_insert ..)) hm hm₁ ho rfl
  obtain ⟨ha',hb',hc₀'⟩ := g.side_view hc y a hv hw hj (hf.sub (subset_insert ..)) hm hm₂ ho' rfl
  have hh := gap (grid₀ := grid₀) a y.pinch hd ha ha'
  have hs₁ := g.unchanged (i₀ := i₀) hc y.dates a hv hw
    (show j ∉ 𝔓 by simp [hne.symm,hj]) hf' hb'
  have hs₂ := g.unchanged (i₀ := i₀) hc y.dates a hv hw
    (show i ∉ 𝚐 by simp [hne,hi]) hf hb
  rw [insert_comm j i S] at hs₁
  exact Beacon.separated_price hm hm₁ hm₂ hm₃ y.surface_count y.surface_count hh
    ((hc₀.and hc₀').mono fun s he => ⟨he.1,he.2,hs₁ s,hs₂ s⟩)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
