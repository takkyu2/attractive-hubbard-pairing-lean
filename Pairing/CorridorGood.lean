module

public import Pairing.CorridorStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Each assigned name with adequate physical stock passes the mass test -/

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

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "x₀" => R.x i
local notation "y₀" => R.y l.y
local notation "W₀" => Table.weight M₀ i l
local notation "σ₀" => σ^Fintype.card I

variable {t : Trip X B C I} {A₁ : X → X → Word B I → Prop} {A₂ : X → X → Word C I → Prop}

variable {α α' : Type} [Fintype α] [Fintype α']
    {z₀ : α → X} {w₀ : α → Word B I} {z₁ : α' → X} {w₁ : α' → Word C I}
    {U : Finset X}

variable {r₀ : ℝ}
local notation "n₈" => ⌊σ⌋₊
variable {b b' : X}
local notation "Δ₇" => (D*σ - n₈)

variable [NeZero L] [Nonempty I] (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) R.u σ H η)
    (s₂ : IntervalCheck L (first A') R.u' σ H η) (s₀ : Roomy I k m σ D H ε c)
    (hη : 0 < η) (he : 12*η ≤ 1) (hs : 0 < σ)
    (hf : 2*⌊σ⌋₊ < L) (hh : (⌊σ⌋₊:ℝ) ≤ D*σ)
    (hr : 0 ≤ r₀) (hz : r₀+D*σ ≤ Z)
include h s₁ s₂ s₀ hη he hs hf hh hr hz

theorem row (hp : R.board.permit i l) (hd : R.FitsPick σ D i l)
    (ht : R.Stock m N σ D H η Z r₀ c i l) :
    2*(M₀).grant D/units (σ₀) l.s ≤ ∑ v, W₀ v := by
  obtain ⟨α,α',ia,ia',z₀,w₀,z₁,w₁,b,b',hc,hc',t₁,t₂,hb,hb',hi,hj,hc₁,hc₂⟩ := ht
  have hD : 0 ≤ D*σ := (Nat.cast_nonneg _).trans hh
  have hZ : D*σ ≤ Z+1 := by linarith only [hr,hz]
  have h₁ := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*σ^2) s₁.lo
  have h₂ := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*σ^2) s₂.lo
  have hx := hb.mono g (show r₀ ≤ Z by linarith only [hz,hD])
  have hy := hb'.mono g (show r₀ ≤ Z by linarith only [hz,hD])
  unfold FitsPick at hd
  cases hn : l.s with
  | none =>
    rw [hn] at hd
    obtain ⟨U,hu,ha,ha',hm⟩ := hc₁ hn
    have ht : r₀+Δ₇ ≤ Z-n₈ := by linarith only [hz]
    simpa only [hn] using R.floor_plain hη he hp hD h₁ h₂ hc hc' h s₁ s₂ t₁ t₂ hZ hx hy hi hj s₀ hn hf
        (hb.mono g (by linarith only [hh,hz])) (hb'.join g hd ht)
        (still g (sub_nonneg.mpr hh) _) hd hu ha ha' hm
  | some a =>
    rw [hn] at hd
    obtain ⟨ha,ha'⟩ := hc₂ a hn
    change inBox g (D*σ) (R.mid a-x₀) ∧ inBox g (D*σ) (y₀-R.mid (!a)) at hd
    simpa only [hn] using R.floor_cut hη he hp hD h₁ h₂ hc hc' h s₁ s₂ t₁ t₂ hZ hx hy hi hj hn
        (hb.join g (hd.1.flip g) hz) (hb'.join g hd.2 hz) hd.1 hd.2 ha ha'

theorem good [Fintype ι] [Fintype Y] (i : ι)
    (hd : ∀ l, R.board.permit i l → R.FitsPick σ D i l)
    (ht : ∀ l, R.board.permit i l → R.Stock m N σ D H η Z r₀ c i l) :
    ((M₀).frame R.board).good (σ₀) ((M₀).grant D) i :=
  fun l hp => R.row h s₁ s₂ s₀ hη he hs hf hh hr hz hp (hd l hp) (ht l hp)

end Rules
end Passage
end AH.Census.Group.Heat.Motion
