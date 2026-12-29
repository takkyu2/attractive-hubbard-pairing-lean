module

public import Pairing.NameRecord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Injectivity of the supported route record for fixed exterior data -/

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
local notation "b₀" => background A A' δ M.u M.u' M.z M.z' (M.x i)

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "ℓ₁" => line r' w'
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S
local notation "𝓓₁" => Roll.Background.inside M.tolls.graph M.weight ℓ₁ f₁ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔽₁" => g.parts ℓ₁ f₁
local notation "𝕆" => g.pool ℓ f₀ S
local notation "𝕆₁" => g.pool ℓ₁ f₁ S
local notation "𝔸" => joinMoves base₀ 𝔽 S
local notation "𝔹" => joinMoves base₀ 𝔽₁ S
local notation "𝔼" => Pulse.separate base₀ 𝔽 S
local notation "𝔼₁" => Pulse.separate base₀ 𝔽₁ S

theorem decode (hr : M.tolls.short) (hw : singly w) (hw' : singly w')
    (hf : 𝓓) (hf' : 𝓓₁) (hs : Simple δ) (hd : Disjoint S₁ S₂)
    (hj : Injective M.y) (he : 𝕆 = 𝕆₁) (hc : cuts ℓ S = cuts ℓ₁ S)
    (hi : i ∈ S) : ℓ i = ℓ₁ i ∧ f₀ i = f₁ i := by
  obtain ⟨hl,hm⟩ := (g.chart hr hw hf hs hd).recover (g.chart hr hw' hf' hs hd) he hc hi hj
  refine ⟨hl,?_⟩
  have ha := g.records i _ _ (hf.1 i hi)
  have hb := g.records i _ _ (hf'.1 i hi)
  have hv := hf.1 i hi
  change g.moves i (ℓ i) (f₀ i) = g.moves i (ℓ₁ i) (f₁ i) at hm
  rw [hm,hl] at ha
  rw [hl] at hv
  exact M.read hs hd hv (hf'.1 i hi) ha hb

omit [Fintype ι] [Fintype Y] in
theorem cancel (ha : 𝔼) (hb : 𝔼₁) (he : 𝔸 = 𝔹) : 𝕆 = 𝕆₁ := by
  have ha₀ : Disjoint 𝕆 base₀ := by
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (ha.1 _ hi) hq' hv
  have hb₀ : Disjoint 𝕆₁ base₀ := by
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (hb.1 _ hi) hq' hv
  change base₀ ∪ 𝕆 = base₀ ∪ 𝕆₁ at he
  exact union_one (by rw [union_comm,he,union_comm]) ha₀ hb₀

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
