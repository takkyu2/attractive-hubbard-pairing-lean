module

public import Pairing.ShieldScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform counts for the observation set, occupied sites and internal moves -/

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

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

local notation "𝘦" => Pulse.array 𝐅 G 𝒱 𝒶 𝒸
local notation "𝘨" => lines δ t U μ β 𝐅
local notation "𝘳" => spacetime δ t U μ β i₀ 𝐅

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙜" => (π (M.x i))

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}
local notation "𝙹" => Beacon.perimeter m k₀ 𝘳 (origin 𝘨 𝘦) (position 𝘨 𝘦)

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙈" => (r₄*r₃+r₄*N+r₄)
local notation "𝙉" => labels Y₅ π ρ 𝙜 (𝙇+1)
local notation "𝙋" => (univ.filter fun x => ρ 𝙜 (π x) ≤ 𝙇)
local notation "𝙍" => (univ.filter fun x => ρ 𝙜 (π x) ≤ 𝙇+r₁)
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇


omit [Fintype J] [Fintype J']

omit [Fintype ι] [Fintype Y] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem Yard.region (y : 𝙏) : (𝙋).card ≤ r₄ :=
  (card_le_card (show 𝙋 ⊆ 𝙍 from fun _ hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (Nat.le_add_right ..)⟩)).trans (y.area i)

omit [Fintype ι] [Fintype Y] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem Yard.surface_count (y : 𝙏) : ((𝙉).card:ℝ) ≤ 𝐘 := by
  have hh : ((univ.filter fun x => ρ 𝙜 (π x) ≤ 𝙇+1).card:ℝ) ≤ r₄ := by
    have he : (univ.filter fun x => ρ 𝙜 (π x) ≤ 𝙇+1) ⊆ 𝙍 := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (Nat.add_le_add_left y.pos _)⟩
    exact_mod_cast (card_le_card he).trans (y.area i)
  rw [labels,card_product,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans y.surface_cost

theorem pieces_le (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hv : 𝑉) (hf : 𝓓)
    (hs : G ⊆ stock₀) (hg : (∀ s ∈ G, ρ 𝙜 (π s.site) ≤ 𝙇)) :
    (𝒱).card + Fintype.card 𝒾 ≤ 𝙈 :=
  g.bound hc a hv hf hs hg (fun x _ => y.visits x) (y.area i)

theorem strips_le (hc : 𝐏) (hs : G ⊆ stock₀) : (∀ s ∈ G, (Sweep.Panel.track T s).card ≤ 4*L) :=
  fun s ha => (hc.fix.size s (hs ha)).trans (by omega)

theorem perimeter_le (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hw : singly w) (hf : 𝓓)
    (hs : G ⊆ stock₀) (hl : 𝒞) (hg : (∀ s ∈ G, ρ 𝙜 (π s.site) ≤ 𝙇)) : 𝙹 ⊆ 𝙉 := by
  have ha := (g.extract hc hw hf hs hl).use
  exact surface a.dist a.step ha.build ha.clock hc.hop hc.temp (y.small hc) hg
    (fun s hx => y.time _ (hs hx)) y.band

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
