module

public import Pairing.CorridorNear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining the physical corridor, the sparse edges, and the mass tests -/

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

variable {Ω : Type} {g : Spectral.Grid δ L}
local notation "k₈" => gapRadius I m σ

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "v₈" => loadScale I m σ
local notation "σ₀" => σ^Fintype.card I

variable {π : X → Ω} {r₀ : ℕ}

open AH.Label
variable {E : Type} [Fintype ι] [Fintype Y] [Fintype Ω] [Fintype E]
    {src dst : E → Ω} {r₁ r₂ b₁ N₀ N₁ : ℕ} {q : ℝ}
    [NeZero L] [Nonempty I]
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) R.u σ H η)
    (s₂ : IntervalCheck L (first A') R.u' σ H η) (s₀ : Roomy I k m σ D H ε c)
    (hs : 0 < σ) (hm : R.Map π σ D H r₀)

include h s₁ s₂ s₀ hs hm

theorem ready
    (hw : Veil.Growth R.dist b₁)
    (hed : ∀ e, R.board.dist (src e) (dst e) ≤ r₂)
    (hd : ∀ z x, (univ.filter fun e => endCell src dst e z = x).card ≤ N₁)
    (hu : R.board.home + r₂ ≤ R.board.walk) (ht : R.board.walk ≤ r₁)
    (hr : R.reach ≤ r₁)
    (hi : ∀ x, (univ.filter fun i => R.board.origin i = x).card ≤ N₀)
    (hj : ∀ x, (univ.filter fun y => R.board.target y = x).card ≤ N₀)
    (hx : ∀ i j, i ≠ j → k₈ < mileage g (R.x j - R.x i))
    (hy : ∀ a b, a ≠ b → k₈ < mileage g (R.y b - R.y a))
    (hk : 1 ≤ k) (hc : 2 ≤ c*v₈) (he : 0 ≤ ε) (hq : Table.cheapEnough I ε D q)
    (hn : 0 ≤ q) (ha : (2 * AH.Fibre.Deck.Layout.cap b₁ r₁ N₀:ℕ) * q ≤ 1) :
    ((M₀).frame R.board).Ready src dst R.board.pin R.dist b₁ r₁ N₀ N₁
      (σ₀) (M₀).top ((M₀).grant D) q :=
  (M₀).ready g h s₁ s₂ R.board (r₀ := r₂)
    ⟨hm.ordinary,R.metric,hm.improve,hm.pinch,hw,hed,hd,hu,ht,hi,hj,fun _ _ => rfl,hr,
      fun _ _ _ hp => hp.1⟩ s₀ (R.checks hx hy) hk hc hs he hq hn ha

omit [Fintype Ω] in
theorem stocked {r : ℝ}
    (hη : 0 < η) (he : 12*η ≤ 1) (hf : 2*⌊σ⌋₊ < L) (hh : (⌊σ⌋₊:ℝ) ≤ D*σ)
    (hr : 0 ≤ r) (hz : r+D*σ ≤ Z) (hu : R.board.home ≤ R.board.walk)
    (ht : ∀ l, R.board.permit i l → R.Stock m N σ D H η Z r c i l) :
    ((M₀).frame R.board).good (σ₀) ((M₀).grant D) i :=
  R.good h s₁ s₂ s₀ hη he hs hf hh hr hz i (fun _ hp => hm.fits hu hp) ht

end Rules
end Passage
end AH.Census.Group.Heat.Motion
