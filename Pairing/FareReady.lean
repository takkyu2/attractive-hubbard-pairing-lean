module

public import Pairing.FareFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All background-freezing estimates for paid paths from geometric separation -/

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

variable [NeZero L] (g : Spectral.Grid δ L)
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) M.u σ H η)
    (s₂ : IntervalCheck L (first A') M.u' σ H η)
local notation "σ₀" => σ^Fintype.card I
local notation "v₈" => loadScale I m σ

open AH.Label
variable {Ω E : Type} [Fintype Ω] [Fintype E] [Fintype ι] [Fintype Y]
    {src dst : E → Ω} {o : ι → Ω} {e₀ : Y → Ω} {pins : Bool → Ω}
    {r₀ r₁ r₂ b₁ N₀ N₁ : ℕ} {q : ℝ} {d₀ ρ : Ω → Ω → ℕ}

variable (C₀ : Cells ι Y Ω)
    (hL : M.Local C₀ src dst ρ b₁ r₀ r₁ N₀ N₁)
local notation "Z₀" => (M.frame C₀)

include g h s₁ s₂ hL

theorem ready [Nonempty I] (s₀ : Roomy I k m σ D H ε c)
    (hr : M.Checks g m σ) (hk : 1 ≤ k) (hc : 2 ≤ c*v₈)
    (hs : 0 < σ) (he : 0 ≤ ε) (hq : cheapEnough I ε D q)
    (hn : 0 ≤ q) (ha : (2 * AH.Fibre.Deck.Layout.cap b₁ r₁ N₀:ℕ) * q ≤ 1) :
    (Z₀).Ready src dst C₀.pin ρ b₁ r₁ N₀ N₁ (σ₀) M.top (M.grant D) q := by
  have hu : C₀.home ≤ C₀.walk := (Nat.le_add_right _ _).trans hL.home
  refine ⟨by positivity,by unfold top; positivity,M.grant_pos,hn,ha,hL.short,hL.growth,?_,
    hL.names,hL.ends,M.tolls.once,?_,?_,hL.degree,M.cap g h s₁ s₂,?_,?_,?_,
    M.sparse g h s₁ s₂ s₀ hr hk hc hs he hq hn⟩
  · intro i x hx
    exact (hL.improve _ _).trans ((le_trans hx hu).trans hL.walk)
  · intro e
    have hh := M.tolls.reach_le e
    change M.range (M.tolls.graph.left e) (M.tolls.graph.right e) ≤ M.reach at hh
    rw [hL.range] at hh
    exact hh.trans hL.width
  · intro i l v hv
    exact (C₀.close hL.short hL.improve hL.pinch hu
      (hL.permitted i l v (M.supported hv).1)).trans hL.walk
  · exact fun _ y hp => C₀.covers hL.dist hL.home hL.edge y hp
  · exact fun _ _ _ hp hy => ⟨hp,hy⟩
  intro e a b hab
  obtain ⟨_,⟨v,hv⟩,v',hv'⟩ := (M.tolls.options e).mp hab
  exact ⟨hL.permitted _ _ _ (M.supported hv).1,hL.permitted _ _ _ (M.supported hv').1⟩

end Table
end Passage
end AH.Census.Group.Heat.Motion
