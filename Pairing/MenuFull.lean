module

public import Pairing.MenuDial
public import Pairing.RetainCommon
public import Pairing.BlankDial

/-! # The physical clock of any scanned path is the clock on the full lattice -/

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

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}
variable {e₁ : J ↪ X} {S₁ : Finset (Coord n)} {t β : ℝ} {h : ℕ}
    {Y₀ : Type} {F₁ : J → Y₀} {d₁ : Y₀}
local notation "𝙌" => scanDial (Embedding.refl X) S₁ T' t β h
local notation "𝙍" => scanDial e₁ S₁ T t β h
local notation "𝙒" => strand e₁ F₁ d₁ A δ x w₀

def includeScan (e₁ : J ↪ X) (F₁ : J → Y₀) (d₁ : Y₀) :
    Retain (Embedding.refl X) e₁ (fun x => ∃ j, F₁ j = d₁ ∧ e₁ j = x) F₁ True d₁ where
  ix := e₁
  same _ := rfl
  down j hj := eq_true ⟨j,hj,rfl⟩
  up _ hk := of_eq_true hk

omit [Fintype I] [Fintype X] in
theorem full_rate [Nonempty X] (hw : 𝙒) (l : Steps w₀) :
    rate (scanDial (Embedding.refl X) S₁ T t β h) A δ x w₀ l =
      rate 𝙍 A δ x w₀ l := by
  let r₁ := includeScan e₁ F₁ d₁
  have hv {z : X} (hz : face e₁ F₁ d₁ z) :
      invFun (Embedding.refl X) z = r₁.ix (invFun e₁ z) := by
    obtain ⟨j,rfl,_⟩ := hz
    rw [leftInverse_invFun e₁.injective,← r₁.same,leftInverse_invFun (Embedding.refl X).injective]
  simp only [rate,scanDial,hv (hw l).1,hv (hw l).2,liveMass,r₁.choices_eq,r₁.live_eq]

omit [Fintype I] [Fintype X] in
theorem full_dial [Nonempty X] (hc : sameClock T' T) (hd : Layout S₁ A) (hw : 𝙒) :
    SameDial A δ u η 𝙌 𝙍 x w₀ := by
  constructor
  · rw [accurate_clock hc hd]
    simp only [Accurate,full_rate hw]
  intro z
  rw [timing_clock hc hd]
  exact (includeScan e₁ F₁ d₁).lift_timing hw z

end Passage
end AH.Census.Group.Heat.Motion
