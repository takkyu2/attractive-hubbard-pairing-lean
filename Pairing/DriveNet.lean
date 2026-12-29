module

public import Pairing.ScopePass
public import Pairing.PulseDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The disjoint sum of the actual recorded moves on a closed inventory -/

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

local notation "𝗑" => Pulse.trim stock₀ 𝔸

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

local notation "𝑲" => (fun x => base₀.filter (fun q => ∃ s, Placed.leg s q ∧ Span.site s = x))

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

variable {D₇ : ℝ}
local notation "𝔞" => Pulse.trim stock₀ base₀
local notation "𝔅₆" => (Fintype.card X * r₃ + Fintype.card X * N)
local notation "𝔠" => (Beacon.stride δ i₀)
local notation "𝔡" => (∑ z ∈ 𝔞, 𝔠 z)
local notation "𝔤" => (∑ z ∈ 𝗑, 𝔠 z)

omit [Fintype J] [Fintype J']

theorem all_trim (hc : 𝐏) (hf : 𝓓) : 𝗑 = 𝔞 ∪ S.biUnion 𝔽 := by
  ext z
  constructor
  · intro hz
    obtain ⟨he,hz⟩ := trim_mem.mp hz
    exact mem_union.mpr ((mem_union.mp he).imp_left fun hh => trim_mem.mpr ⟨hh,hz⟩)
  intro hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨h,h'⟩ := trim_mem.mp h
    exact trim_mem.mpr ⟨mem_union_left _ h,h'⟩
  exact trim_mem.mpr ⟨mem_union_right _ h,witnessed (g.packed hc hf) h⟩

theorem sum_trim (hc : 𝐏) (hw : singly w) (hf : 𝓓) :
    𝔤 = 𝔡 + ∑ i ∈ S, ∑ z ∈ 𝔽 i, 𝔠 z := by
  have hs := (g.inserts hc hw hf).distinct hc.geom hc.env
  have hd : Disjoint 𝔞 (S.biUnion 𝔽) := by
    refine disjoint_left.mpr fun z hz he => ?_
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (hs.1 i hi) (trim_mem.mp hz).1 h
  rw [g.all_trim hc hf,sum_union hd,sum_biUnion (show (S : Set ι).PairwiseDisjoint 𝔽 from fun _ hi _ hj hn => hs.2 _ hi _ hj hn)]

theorem fleet (hc : 𝐏) (y : 𝙏) (a : 𝐵) (hf : 𝓓) : (𝗑).card ≤ 𝔅₆ := by
  have hd : 𝔞 ⊆ univ.biUnion 𝑲 := by
    intro v hv
    obtain ⟨h,s,_,hs⟩ := trim_mem.mp hv
    exact mem_biUnion.mpr ⟨s.site,mem_univ _,mem_filter.mpr ⟨h,s,hs,rfl⟩⟩
  have hc' : S.card ≤ Fintype.card X :=
    (card_le_univ _).trans (Fintype.card_le_of_injective _ hc.geom.x)
  rw [g.all_trim hc hf]
  refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine (card_le_card hd).trans (card_biUnion_le.trans ((sum_le_sum
      fun x _ => y.visits x).trans ?_))
    rw [sum_const,smul_eq_mul,card_univ]
  refine card_biUnion_le.trans ((sum_le_sum fun i hi =>
    a.size (hf.1 i hi) (g.taken hf hi)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc'

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
