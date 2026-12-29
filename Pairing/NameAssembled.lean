module

public import Pairing.NameMark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No freedom of assignment remains in an assembled electronic record -/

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
local notation "u₀" => M.u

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
local notation "𝔸" => joinMoves base₀ 𝔽 S
local notation "𝔹" => joinMoves base₀ 𝔽₁ S
local notation "𝔼" => Pulse.separate base₀ 𝔽 S
local notation "𝔼₁" => Pulse.separate base₀ 𝔽₁ S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S
local notation "𝖡" => Socket.links C₀ ℓ₁ S
local notation "𝖦" => Assembly T' stock₀ 𝔸 (Ends.row 𝖠) (Ends.col 𝖠)
local notation "𝖧" => Assembly T' stock₀ 𝔹 (Ends.row 𝖡) (Ends.col 𝖡)
local notation "𝖩" => guarded δ T' 𝔸 (Ends.row 𝖠) (Ends.col 𝖠)
local notation "𝖪" => guarded δ T' 𝔹 (Ends.row 𝖡) (Ends.col 𝖡)

theorem assembled (hr : M.tolls.short) (hw : singly w) (hw' : singly w')
    (hf : 𝓓) (hf' : 𝓓₁) (hs : Simple δ) (hd : Disjoint S₁ S₂)
    (hj : Injective M.y) (hc : C₀.Distinct) (hl : Injective C₀.loss)
    (ha : 𝔼) (hb : 𝔼₁) (hu : 𝖦) (hv : 𝖧) (hu' : 𝖩) (hv' : 𝖪)
    (hu₀ : ∀ q ∈ 𝔸, openHop δ T' q) (hv₀ : ∀ q ∈ 𝔹, openHop δ T' q) :
    ∀ i ∈ S, ℓ i = ℓ₁ i ∧ f₀ i = f₁ i := by
  have he := hu.known hv hu' hv' hu₀ hv₀
  have he' := g.cancel ha hb he
  have hc' : cuts ℓ S = cuts ℓ₁ S := by
    rw [he] at hu
    exact cuts_equal hc hl (Set.Subset.antisymm (hu.lost hv) (hv.lost hu))
  exact fun _ hi => g.decode hr hw hw' hf hf' hs hd hj he' hc' hi

omit [Fintype X] [AddCommGroup X] [Fintype Y] [Fintype I] [Fintype B] [Fintype C] in
theorem full {l l' : ι → Pick Y}
    (h : ∀ i ∈ (univ : Finset ι), l i = l' i ∧ f₀ i = f₁ i) :
    l = l' ∧ f₀ = f₁ :=
  ⟨funext fun i => (h _ (mem_univ i)).1,funext fun i => (h _ (mem_univ i)).2⟩

omit [Fintype ι] [Fintype Y] in
theorem line_eq (h : ℓ = ℓ₁) : r = r' ∧ w = w' :=
  ⟨Equiv.ext fun i => congrArg Pick.y (congrFun h i),
    funext fun i => congrArg Pick.s (congrFun h i)⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
