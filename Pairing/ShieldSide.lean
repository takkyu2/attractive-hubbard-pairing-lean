module

public import Pairing.ShieldLook
public import Pairing.ShieldUnchanged
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local comparison valid on either side of a distant insertion -/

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
local notation "ℓ₁" => line r' w'

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔽₁" => g.parts ℓ₁ f₁
local notation "𝔸" => joinMoves base₀ 𝔽 S
local notation "𝔹" => joinMoves base₀ 𝔽₁ S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S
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
local notation "𝒱" => Pulse.trim G 𝔸
local notation "𝒾" => Included 𝐓 G
local notation "𝒶" => (fun q : 𝒾 => Ends.row 𝖠 (Subtype.val q))
local notation "𝒸" => (fun q : 𝒾 => Ends.col 𝖠 (Subtype.val q))

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝔓" => insert i S
local notation "𝔊" => joinMoves base₀ 𝔽 𝔓
local notation "𝔉" => Socket.links C₀ ℓ 𝔓
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓

local notation "𝘢" => Included 𝔑 G
local notation "𝘣" => (fun k : 𝘢 => Ends.row 𝔉 (Subtype.val k))
local notation "𝘤" => (fun k : 𝘢 => Ends.col 𝔉 (Subtype.val k))
local notation "𝘥" => Pulse.trim G 𝔊
local notation "𝘦" => Pulse.array 𝐅 G 𝒱 𝒶 𝒸
local notation "𝘧" => Pulse.array 𝑐 G 𝘥 𝘣 𝘤
local notation "𝘨" => lines δ t U μ β 𝐅
local notation "𝘩" => lines δ t U μ β 𝑐
local notation "𝘳" => spacetime δ t U μ β i₀ 𝐅
local notation "𝘴" => spacetime δ t U μ β i₀ 𝑐

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙝" => labels Y₇ π ρ 𝙜 r₁
local notation "𝙞" => Socket.extend 𝐄 𝙖 ℓ 𝙝
local notation "𝙟" => Beacon.fence (n := n) (I := I) 𝙞 k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

local notation "𝔲" => (stock₀.filter fun s => ρ 𝙜 (π (Span.site s)) ≤ r₂)
local notation "𝔳" => spanOf stock₀ 𝔲 𝔸 𝖠

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙑" => Ends.valid 𝐓 𝘳
local notation "𝙒" => Ends.valid 𝔑 𝘴


local notation "𝚊" => origin 𝘨 𝘦
local notation "𝚋" => position 𝘨 𝘦
local notation "𝚌" => origin 𝘩 𝘧
local notation "𝚍" => position 𝘩 𝘧

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}
local notation "𝚛" => (π (M.x j))
local notation "𝚜" => labels Y₅ π ρ 𝚛 (𝙇+1)
local notation "𝚠" => (ρ 𝙜 𝚛)

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 2000000 in
theorem side_view (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hv : 𝑉) (hw : singly w)
    (hi : i ∉ S) (hf : h₁₁) (hm : 𝙑) (hm' : 𝙒) (ho : (∀ᶠ u in atTop, ∀ z ∈ 𝙉, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) (he : G = 𝔳) :
    (∀ x, Beacon.touches k₀ 𝚊 𝚋 𝙉 x → ρ 𝙜 (π (Prod.snd x)) ≤ 𝙇+1) ∧ (∀ u, 𝙟 u = 0 → u ∈ Set.range 𝚊) ∧ (∀ᶠ s : ℝ in atTop, Beacon.Lookout δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 s) (Ends.put 𝔑 𝘴 s) 𝚊 𝚋 𝚌 𝚍 𝙟 𝙉) := by
  subst G
  have hd : r₁ ≤ r₂ := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans y.depth)
  obtain ⟨hs,hl,hr,_,hg⟩ := g.core hc a hv hw hf y.idle hd
  have hb := g.buffer (grid₀ := grid₀) (base₀ := base₀) (C₀ := C₀) (f₀ := f₀) (S := S)
    y.dates a hv y.pinch y.clock y.depth (y.room i)
  exact ⟨g.touch_radius (g.extract hc hw (hf.sub (subset_insert i S)) hs hl) hg,
    g.lookout hc y a hv hw hi hf hs hl hr hg hb hm hm' ho⟩

omit [Fintype J] [Fintype J'] [Fintype ι] [Fintype Y] [Fintype κ] [Fintype κ'] in
theorem gap (a : 𝐵) (hp : (∀ b, ρ (π (Prod.snd (p₀ b))) (π (Prod.snd (p₀ (!b)))) = 0)) (hd : 𝙇+1 + d₇ + (𝙇+1) < 𝚠)
    (ha : (∀ x, Beacon.touches k₀ u₆ v₆ 𝙉 x → ρ 𝙜 (π (Prod.snd x)) ≤ 𝙇+1)) (hb : (∀ x, Beacon.touches k₀ u₈ v₈ 𝚜 x → ρ 𝚛 (π (Prod.snd x)) ≤ 𝙇+1)) :
    ∀ x, Beacon.touches k₀ u₆ v₆ 𝙉 x → ∀ y, Beacon.touches k₀ u₈ v₈ 𝚜 y → d₇ < 𝘉 x y := by
  intro x hx y hy
  by_contra! h
  have he := contracted (grid₀ := grid₀) a.dist a.step hp x y
  exact (not_le.mpr hd) ((a.dist.tri _ (π y.2) _).trans
    (Nat.add_le_add ((a.dist.tri _ (π x.2) _).trans
      (Nat.add_le_add (ha _ hx) (he.trans h))) ((a.dist.symm _ _).le.trans (hb _ hy))))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
