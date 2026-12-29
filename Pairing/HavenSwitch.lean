module

public import Pairing.HavenWall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All partial paintings agree outside the common window -/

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

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}
local notation "𝑙" => rider 𝐄 ℓ 𝔽

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛢" => univ.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝛤" => Beacon.fence (n := n) (I := I) 𝛢 k₀
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ
local notation "𝛲" => changesIn I 𝛬 𝐅 𝛤
local notation "𝛴" => paint I T φ
local notation "𝛵" => changesIn I 𝐅 𝛴 𝛤

omit [Fintype J] [Fintype J']

theorem toward_base (hc : 𝐏) (hd : 𝙛) (a : 𝐵) (hw : singly w) (hf : 𝓓) :
    𝛵 := by
  intro j x p hp hh
  obtain ⟨q,hq⟩ := ((g.inserted hc hw hf).use.clock j x).mpr ⟨p,hp⟩
  by_cases hz : ∀ i ∈ S, 𝑙 i (pinSlot X I j,x) = 0
  · apply False.elim
    apply hh
    simp only [frame,paint,hq,Option.map_some,overlay,sum_eq_zero hz,add_zero] at hp ⊢
    exact hp
  push Not at hz
  obtain ⟨i,hi,hn⟩ := hz
  have hu : Wire.zIndex n j ∈ S₁ ∪ S₂ := by
    by_contra ht
    rw [mem_union,not_or] at ht
    exact hn (((g.inserts hc hw hf).bits i hi).outside _ _ ht.1 ht.2)
  unfold Beacon.fence
  apply ite_eq_left
  refine (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
    ⟨hd.pins _ hu,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩)
  have hs := g.spots hc hw hf hi
  rcases mem_union.mp hu with he|he
  · exact hs.1.kept (W := fun y => ρ (π (M.x i)) (π y) ≤ r₁) hc.geom.front he hn (a.early _ _ _ (hf.1 i hi))
  exact hs.2.kept (W := fun y => ρ (π (M.x i)) (π y) ≤ r₁) hc.geom.rear he hn (a.late _ _ _ (hf.1 i hi))

theorem common_change (hc : 𝐏) (hd : 𝙛) (a : 𝐵) (hw : singly w) (hf : 𝓓)
    (h₀ : 𝛭) : 𝛲 := by
  have hs : singly (AH.Label.shut ι) := .inl rfl
  have ht := g.toward_base hc hd a hw hf
  have hf₀ := g.toward_base hc hd a hs h₀
  intro j x p hp hh
  by_cases he : 𝛴 j = some (x,p)
  · have h₁ := (g.inserted hc hw hf).use.clock
    have h₂ : sameClock 𝐅 𝛴 :=
      fun u v => (h₁ u v).symm.trans (paint_clock u v)
    exact ht.swap h₂ _ _ _ he hh
  exact hf₀ _ _ _ hp he

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
