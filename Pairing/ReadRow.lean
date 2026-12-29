module

public import Pairing.ReadRider
public import Pairing.GuardRecord

/-! # Both halves of each installed row can be read in the output record -/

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

/-- Evidence on the electronic sample itself. The gate is either closed
or records the indicated central insertion. -/
structure ReadRoute (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (x y : X) (p : Bool → X) (s : Option Bool)
    (v : Route X I A A') : Prop where
  first : TimedWord A δ T x v.1.2.2.1 v.2.1
  last : TimedWord A' δ T v.1.2.1 v.1.2.2.2 v.2.2
  gate : middle p v.1.1 v.1.2.1 s
  left : dest δ v.1.2.2.1 = v.1.1 - x
  right : dest δ v.1.2.2.2 = y - v.1.2.1

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w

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
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

theorem present_in_output (h : 𝐏) (hw : singly w) (hf : 𝓓) (hi : i ∈ S)
    (q : Block X I n) (hq : q ∈ 𝔽 i) : q.valid (finePins I 𝐅) := by
  have ht : q ∈ 𝗑 := trim_mem.mpr
    ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hq⟩),
      _,g.packed h hf i hi q hq _ q.leg_lower,q.leg_lower⟩
  exact (g.inserted h hw hf).use.build.valid (.inl ⟨q,ht⟩)

theorem read_row (h : 𝐏) (hw : singly w) (hf : 𝓓) (hi : i ∈ S) :
    ReadRoute A A' δ 𝐅 (M.x i) (M.y (r i)) M.mid (w i) (f₀ i) := by
  have ha := g.inserts h hw hf
  have hc := (g.admissible h hw hf).clear
  have hy := g.present_in_output h hw hf hi
  obtain ⟨V₁,V₂,he,hl,hv⟩ := g.taken hf hi
  rw [hv] at hy
  exact ⟨TimedWord.riding he h.geom.front (fun q hq => hy q (mem_union_left _ hq))
      hc hi (ha.bits _ hi).first,
    TimedWord.riding hl h.geom.rear (fun q hq => hy q (mem_union_right _ hq))
      hc hi (ha.bits _ hi).last,ha.paths.gate _ hi,ha.paths.left _ hi,ha.paths.right _ hi⟩

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
