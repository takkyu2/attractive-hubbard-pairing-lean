module

public import Pairing.ScopeRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common clock changes only within the union over differing views -/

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
local notation "𝑙" => rider 𝐄 ℓ 𝔽

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙥" => (fun x => ρ 𝙜 (π x) ≤ r₁)

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₁ univ
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ

local notation "𝝖" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝝙" => g.parts 𝛪 f₁
local notation "𝝜" => g.frame 𝐄 φ ℓ f₀ univ
local notation "𝝝" => rider 𝐄 𝛪 𝝙
local notation "𝝟" => (fun j => (𝛪 j,f₁ j))
local notation "𝝠" => (fun j => (ℓ j,f₀ j))
local notation "𝝣" => S₆.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝝥" => Beacon.fence (n := n) (I := I) 𝝣 k₀
local notation "𝝫" => changesIn I 𝛬 𝝜 𝝥

omit [Fintype J] [Fintype J']

theorem person_mask (hc : 𝐏) (hd : 𝙛) (a : 𝐵) (hw : singly w)
    (hf : 𝝖) (hi : i ∈ S₆) (j : Fin (side n)) (x : X)
    (hn : 𝑙 i (pinSlot X I j,x) ≠ 0) :
    𝝥 (pinSlot X I j,x) = 0 := by
  have hi' := mem_univ i
  have hu : Wire.zIndex n j ∈ S₁ ∪ S₂ := by
    by_contra ht
    rw [mem_union,not_or] at ht
    exact hn (((g.inserts hc hw hf).bits i hi').outside _ _ ht.1 ht.2)
  unfold Beacon.fence
  apply ite_eq_left
  refine mem_biUnion.mpr ⟨i,hi,mem_product.mpr
    ⟨hd.pins _ hu,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  have hs := g.spots hc hw hf hi'
  rcases mem_union.mp hu with he|he
  · exact hs.1.kept (W := 𝙥) hc.geom.front he hn (a.early _ _ _ (hf.1 i hi'))
  exact hs.2.kept (W := 𝙥) hc.geom.rear he hn (a.late _ _ _ (hf.1 i hi'))

theorem scope_paint (hc : 𝐏) (hd : 𝙛) (a : 𝐵) (hw : singly w)
    (hf : 𝝖) (h₀ : 𝛭) (he : (∀ i ∉ S₆, 𝝟 i = 𝝠 i)) : 𝝫 := by
  intro j x p hp hh
  by_contra hn
  obtain ⟨q,hq⟩ := ((g.inserted hc (.inl rfl) h₀).use.clock j x).mpr ⟨p,hp⟩
  have hm : overlay φ 𝝝 univ (pinSlot X I j,x) = overlay φ 𝑙 univ (pinSlot X I j,x) := by
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ S₆
    · have h₁ := g.person_mask hc hd a (.inl rfl) h₀ hi j x
      have h₂ := g.person_mask hc hd a hw hf hi j x
      exact (not_ne_iff.mp (mt h₁ hn)).trans (not_ne_iff.mp (mt h₂ hn)).symm
    obtain ⟨hr,ht⟩ := Prod.mk.inj (he i hi)
    simp only [rider,Pulse.middle,parts,hr,ht]
  apply hh
  simp only [frame,paint,hq,Option.map_some] at hp ⊢
  rwa [← hm]

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
