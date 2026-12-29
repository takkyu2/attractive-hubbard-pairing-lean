module

public import Pairing.FareTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of possible contact with any one fixed microscopic partner -/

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
local notation "Θ" => ((∑ b, M.u b) + (∑ b, M.u' b))
local notation "D₀" => M.base i l

variable [NeZero L] (g : Spectral.Grid δ L)
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) M.u σ H η)
    (s₂ : IntervalCheck L (first A') M.u' σ H η)
local notation "b₈" => (8:ℝ)^Fintype.card I
local notation "σ₀" => σ^Fintype.card I
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "v₈" => loadScale I m σ
local notation "d₁" => first A
local notation "d₂" => first A'

local notation "t₃" => (Sigma.fst v')
local notation "b₁" => (one (M.x j))
local notation "b₂" => (one (t₃.2.1))
local notation "r₁" => (path (t₃.2.2.1))
local notation "r₂" => (path (t₃.2.2.2))
local notation "F₃" => (fun a : Route X I A A' => ¬free δ d₁ d₂ M.u M.u' (M.x i) (M.x j) (Sigma.fst a) t₃)

variable [Nonempty I] (s₀ : Roomy I k m σ D H ε c)
    (hr : M.Checks g m σ) (hk : 1 ≤ k)
    (hne : i ≠ j) (ha : Tolls.compatible l l') (hv : M.weight j l' v' ≠ 0)
include g h s₁ s₂ s₀ hr hk hne ha hv

theorem loss_closed (hl : l.s = none) (hc : 2 ≤ c*v₈) :
    (∑ a, if F₃ a then D₀ a else 0) ≤ ε*((b₈)^2+2)/σ₀ := by
  have hu := M.upper (i := i) (l := l)
  rw [hl] at hu
  have hn : Fintype.card Unit ≤ k := by simpa
  obtain ⟨hx,hy⟩ := hr.sides hne ha hv
  let U := ({t₃.1,t₃.2.1} : Finset X)
  have hw : (U.card:ℝ) ≤ c*v₈ := by
    refine le_trans ?_ hc
    have hU : U.card ≤ 2 := (card_insert_le ..).trans (by simp)
    exact_mod_cast hU
  refine contact_closed (F := F₃) g h s₁ s₂ s₀ b₁ r₁ b₂ r₂
    (fun _ => hr.left _ _ _ hv) (fun _ => hr.right _ _ _ hv) hn hn hx hy M.base_nn
    (fun z hz _ => M.loses z hz _) hu hw ?_ ?_
  · intro a
    rw [M.earlier_end hv]
    exact mem_insert_self ..
  exact fun _ => mem_insert_of_mem (mem_singleton_self _)

theorem loss_open {z : Bool} (hl : l.s = some z) :
    (∑ a, if F₃ a then D₀ a else 0) ≤ 2*ε*b₈/(σ₀)^2 := by
  have hu := M.upper (i := i) (l := l)
  rw [hl] at hu
  have hn : Fintype.card Unit ≤ k := by simpa
  obtain ⟨hx,hy⟩ := hr.sides hne ha hv
  obtain ⟨hp,hq⟩ := hr.gap (ha.2.resolve_left (by simp [hl])) hv z
  exact contact_open (F := F₃) g h s₁ s₂ s₀ b₁ r₁ b₂ r₂
    (fun _ => hr.left _ _ _ hv) (fun _ => hr.right _ _ _ hv) hn hn hx hy M.base_nn
    (fun a hz _ => M.loses a hz _) hu hp hq

end Table
end Passage
end AH.Census.Group.Heat.Motion
