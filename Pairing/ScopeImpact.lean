module

public import Pairing.ScopeGallery
public import Pairing.MeterTorus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A threshold decision can change only inside a rare set computed before the edit -/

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

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

local notation "𝘯" => GapScales (dt (side n)*(β*U/2)) 𝐘 L h

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙘" => (fun z : Beacon.Label m X => π (Prod.snd z))
local notation "𝙜" => (π (M.x i))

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

local notation "𝛣" => univ.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛯" => spacetime δ t U μ β i₀ 𝛬

local notation "𝝖" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝝗" => Socket.links 𝐄 ℓ univ
local notation "𝝜" => g.frame 𝐄 φ ℓ f₀ univ
local notation "𝝞" => spacetime δ t U μ β i₀ 𝝜
local notation "𝝟" => (fun j => (𝛪 j,f₁ j))
local notation "𝝠" => (fun j => (ℓ j,f₀ j))
local notation "𝝢" => (univ.filter fun j => 𝝟 j ≠ 𝝠 j)

variable {J₀ : ℕ} [NeZero J₀] {lot : Beacon.Bond m X → Fin J₀}
    {r₆ r₇ r₈ : ℕ} {q₉ : ℝ}
local notation "𝞣" => Beacon.levelAt δ t β b₇ 𝐘 k₀ 𝘉
local notation "𝞤" => Beacon.readLevel (n := n) δ t U μ β b₇ 𝐘 i₀ k₀ 𝘉
local notation "𝞥" => (Veil.Gate.tick (lot (z₀,z₁)))
local notation "𝞦" => (𝞤 𝛬 (z₀,z₁) ≤ 𝞥)
local notation "𝞪" => (ρ (π (Prod.snd z₀)) 𝙜 + r₇ < r₈)
local notation "𝞫" => Veil.Lens.impact ρ 𝘈 𝙘 Y₈ (r₆+r₇) r₈ q₉ 𝞤 (𝛬,lot)

variable [Fintype Ω]

omit [Fintype J] [Fintype J'] in
set_option maxHeartbeats 3300000 in
theorem change_impact (hc : 𝐏) (y : 𝙏) (a : 𝐵)
    (hg : 𝘯) (h₀ : 𝛭) (hm : (𝛯).det ≠ 0) (ho : (∀ z ∈ 𝛣, Beacon.LitAt δ t β b₇ 𝐘 k₀ 𝘉 𝛬 𝛯 z))
    (hw : singly w) (hf : 𝝖) (ha : (∀ j, ρ (π (Prod.snd z₀)) (π (M.x j)) < ρ (π (Prod.snd z₀)) 𝙜 → 𝝟 j = 𝝠 j))
    (hk : 2*(𝙇+1)+8 ≤ r₆) (hq : 0 ≤ q₉) (hu : q₉ ≤ 1) (hs : 1/b₇ ≤ q₉^(r₇+4))
    (hz : z₀ ∈ Y₈) (hx : ρ 𝙜 o ≤ r₇) (hr : 𝞪)
    (hflip : ¬(𝞦 ↔ (∀ᶠ u in atTop, 𝞣 𝝜 (Ends.put 𝝗 𝝞 u) (z₀,z₁) ≤ 𝞥))) : o ∈ 𝞫 := by
  have he : ∀ i ∉ 𝝢, 𝝟 i = 𝝠 i := fun i hi =>
    not_ne_iff.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨hzone,_,hgal⟩ := g.scope_gallery (S₆ := 𝝢) (grid₀ := grid₀) (i₀ := i₀)
    hc y a hg h₀ hm (fun z hz => by
      obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
      exact ho _ (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)) hw hf he rfl
  have ht := (g.inserted hc (.inl rfl) h₀).clock (g.inserted hc hw hf)
  by_contra hn
  apply hflip
  refine Iff.trans (Filter.eventually_const (f := (atTop : Filter ℝ))).symm ?_
  apply Filter.eventually_congr
  filter_upwards [hgal] with s h₁
  by_contra hh
  apply hn
  have hb : 1 ≤ b₇ := le_trans (by norm_num) y.root
  refine h₁.impact grid₀ ht (Veil.direct p₀ _) a.dist (Beacon.envelope_sum grid₀ p₀ y.dim hb)
    (contracted a.dist a.step y.pinch) ?_ ha hk hq hu hs hz hx hr hh
  intro z hz
  obtain ⟨j,hj,h⟩ := hzone z hz
  exact ⟨j,(mem_filter.mp hj).2,h⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
