module

public import Pairing.ShieldBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compare the genuine free-fermion determinant for two partial configurations -/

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
local notation "𝘫" => Photo.Matched δ 𝐅 𝑐 𝘨 𝘩 𝘦 𝘧 L
local notation "𝘬" => Pulse.massCost δ t U μ β 𝐅 𝘦 𝒱
local notation "𝘮" => Pulse.massCost δ t U μ β 𝑐 𝘧 𝘥
local notation "𝘳" => spacetime δ t U μ β i₀ 𝐅
local notation "𝘴" => spacetime δ t U μ β i₀ 𝑐
local notation "𝘵" => Real.log (Ends.value 𝐓 𝘳)
local notation "𝘶" => Real.log (Ends.value 𝔑 𝘴)

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙝" => labels Y₇ π ρ 𝙜 r₁
local notation "𝙞" => Socket.extend 𝐄 𝙖 ℓ 𝙝

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀


variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙈" => (r₄*r₃+r₄*N+r₄)
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)
local notation "𝙋" => (univ.filter fun x => ρ 𝙜 (π x) ≤ 𝙇)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙑" => Ends.valid 𝐓 𝘳
local notation "𝙒" => Ends.valid 𝔑 𝘴
local notation "𝙓" => Beacon.innerError (Fintype.card I) 𝙈 r₄ H₇ 𝐘 (dt (side n)*(β*U/2))
local notation "𝙔" => (2*(𝙓+𝙓+(((Finset.card 𝙉):ℝ)/𝐘^800)/2))


omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 1900000 in
theorem comparison (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hv : 𝑉)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁)
    (hs : G ⊆ stock₀) (hl : 𝒞) (hr : 𝔍) (hg : (∀ s ∈ G, ρ 𝙜 (π s.site) ≤ 𝙇))
    (hb : (∀ u, ∀ z ∈ 𝙞, 𝘉 (𝙖 u) z < 4096 → Pulse.through G u)) (hm : 𝙑) (hm' : 𝙒)
    (ho : (∀ᶠ u in atTop, ∀ z ∈ 𝙉, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) :
    𝘫 ∧ |𝘶 - 𝘵 - (𝘮 - 𝘬)| ≤ 𝙔 := by
  have hf₀ := hf.sub (subset_insert i S)
  have h₁ := g.extract hc hw hf₀ hs hl
  have h₂ := g.extract hc hw hf hs hr
  have hgap := (hc.early _ _ _ (hf.1 i (mem_insert_self ..))).scales
  have hp : (∀ s ∈ G, s.site ∈ 𝙋) := fun _ hh => mem_filter.mpr ⟨mem_univ _,hg _ hh⟩
  exact InteriorMove.price grid₀ h₁ h₂ y.dim hc.simple hc.hop hc.attr hc.temp y.nn y.one y.chem_eq
    y.strong y.root y.scale_eq y.lower y.upper y.stages y.step hgap y.rare hm hm' hb
    (g.mask_pin hc y.dates a hw hi hf) (mask_ends hc y.dates hw) (mask_off y.dates a hv)
    (g.perimeter_le hc y a hw hf₀ hs hl hg) ho (strips_le hc hs) hp y.region
    (fun _ hh => y.time _ (hs hh)) y.duration_le
    (g.pieces_le hc y a hv hf₀ hs hg) (g.pieces_le hc y a hv hf hs hg)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
