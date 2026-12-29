module

public import Pairing.ShieldPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-edit error bound is independent of the total volume -/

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
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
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
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑐" => g.frame 𝐄 φ ℓ f₀ 𝔓
local notation "𝑞" => binError (Fintype.card I) R K E η
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E

local notation "𝘲" => Roll.change W₁ i S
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
local notation "𝙈" => (r₄*r₃+r₄*N+r₄)
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝙑" => Ends.valid 𝐓 𝘳
local notation "𝙒" => Ends.valid 𝔑 𝘴
local notation "𝙓" => Beacon.innerError (Fintype.card I) 𝙈 r₄ H₇ 𝐘 (dt (side n)*(β*U/2))
local notation "𝙔" => (2*(𝙓+𝙓+(((Finset.card 𝙉):ℝ)/𝐘^800)/2))
local notation "𝙕" => (𝙔 + Photo.cost (R+R) 𝐘 + 2*𝑞 + 2*𝑞 + N*(12*η))


local notation "𝙄" => (2*(𝙓+𝙓+(𝐘/𝐘^800)/2))
local notation "𝙅" => (𝙄 + Photo.cost (R+R) 𝐘 + 2*𝑞 + 2*𝑞 + N*(12*η))

omit [Fintype J] [Fintype J'] [Fintype ι] [Fintype Y] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem Yard.fee (y : 𝙏) : 𝙕 ≤ 𝙅 := by
  have hp : 0 ≤ 𝐘 := le_trans (by norm_num) y.strong
  have hc := div_le_div_of_nonneg_right (y.surface_count (i := i)) (pow_nonneg hp 800)
  linarith only [hc]

set_option maxHeartbeats 2100000 in
theorem single (hc : 𝐏) (y : 𝙏) (a : 𝑤) (hv : 𝑉)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁) (hm : 𝙑) (hm' : 𝙒)
    (ho : (∀ᶠ u in atTop, ∀ z ∈ 𝙉, Beacon.Readable δ t β b₇ 𝐘 k₀ 𝘉 𝐅 (Ends.put 𝐓 𝘳 u) z)) :
    |𝘶 - 𝘵 - 𝘲| ≤ 𝙅 := by
  have hd : r₁ ≤ r₂ := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans y.depth)
  obtain ⟨hs,hl,hr,hp,hg⟩ := g.core hc a.bounds hv hw hf y.idle hd
  have hb := g.buffer (grid₀ := grid₀) (base₀ := base₀) (C₀ := C₀) (f₀ := f₀) (S := S)
    y.dates a.bounds hv y.pinch y.clock y.depth (y.room i)
  obtain ⟨ha,hq⟩ := g.comparison hc y a.bounds hv hw hi hf hs hl hr hg hb hm hm' ho
  have hs₁ := (hc.early _ _ _ (hf.1 i (mem_insert_self ..))).scales
  exact (g.edit_cost hc a hw hi hf y.chem_eq (y.small hc) y.fine hs₁ hs hl hr hp ha hq).trans y.fee

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
