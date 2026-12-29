module

public import Pairing.ShieldSingle
public import Pairing.EndsCross
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A complete local inverse comparison for each partial edit -/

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

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 2400000 in
theorem lookout (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hv : 𝑉)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁)
    (hs : G ⊆ stock₀) (hl : 𝒞) (hr : 𝔍) (hg : (∀ s ∈ G, ρ 𝙜 (π s.site) ≤ 𝙇))
    (hb : (∀ u, ∀ z ∈ 𝙞, 𝘉 (𝙖 u) z < 4096 → Pulse.through G u)) (hm : 𝙑) (hm' : 𝙒)
    (ho : (∀ᶠ u in atTop, ∀ z ∈ 𝙉, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) :
    (∀ u, 𝙟 u = 0 → u ∈ Set.range 𝚊) ∧ (∀ᶠ s : ℝ in atTop, Beacon.Lookout δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 s) (Ends.put 𝔑 𝘴 s) 𝚊 𝚋 𝚌 𝚍 𝙟 𝙉) := by
  have hf₀ := hf.sub (subset_insert i S)
  have h₁ := g.extract hc hw hf₀ hs hl
  have h₂ := g.extract hc hw hf hs hr
  have hgap := (hc.early _ _ _ (hf.1 i (mem_insert_self ..))).scales
  have hz := h₁.depth grid₀ hc.hop hc.attr y.strong y.lower y.stages y.step hgap y.rare hb
  have hd := g.mask_pin hc y.dates a hw hi hf
  obtain ⟨hr₀,hc₀,_⟩ := h₁.equal h₂ hz hd
  have hh := h₁.aligned h₂ hm.1 hm'.1 hr₀ hc₀ (mask_ends hc y.dates hw) (mask_off y.dates a hv)
  have ht : (occupiedSteps 𝐅).card ≤ L := by
    rw [← Photo.occupied h₁.use.clock]
    exact y.rare
  have ht' := strips_le hc hs
  obtain ⟨j,hj,hj',_⟩ := h₁.slots
  obtain ⟨k,hk,hk',_⟩ := h₂.slots
  refine ⟨fun u hu => (hz.inside u hu).1,?_⟩
  filter_upwards [ho,Ends.eventually_regular hm,Beacon.steep_eventually 𝘉 b₇] with s hobs hdet hsteep
  let _ : LinearOrder (Pulse.Part 𝐅 G 𝒱 𝒾) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (Pulse.Part 𝑐 G 𝘥 𝘢) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hlook := Beacon.ends_lookout grid₀ y.stages y.step y.dim hc.simple hc.hop hc.attr hc.temp y.nn
    y.one y.chem_eq y.strong y.root y.scale_eq y.lower y.upper hgap ht hdet hh
    h₁.use.build.tiled h₂.use.build.tiled (h₁.buffer hb) hr₀ hc₀ (h₁.clock h₂) hd
    (g.perimeter_le hc y a hw hf₀ hs hl hg) hobs h₁.use.alone h₂.use.alone
    (h₁.short ht') (h₂.short ht') hj hj' hk hk' hsteep
  convert hlook using 1

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
