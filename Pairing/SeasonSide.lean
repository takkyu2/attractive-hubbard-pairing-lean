module

public import Pairing.SeasonExclude
public import Pairing.CorridorStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent endpoint data can have unrelated fleets and unrelated scan embeddings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

local notation "𝘭₀" => (m:ℝ)
local notation "𝘭₂" => (occupancyCap I K₃ ν)
local notation "𝘭₃" => (physicalFactor K₃)
local notation "𝘭₄" => (bulk 1 (r+1))
local notation "𝘭₅" => (64*𝘭₃/v)
local notation "𝘭₆" => (2*𝘭₄*𝘭₅+2 ≤ 𝘭₀)
local notation "𝘭₇" => (𝘭₄*𝘭₀^2*𝘭₂)

open Heat.Motion.Passage Fibre Fibre.Lane Sweep.Panel Spectral
variable {X B B' J J' ι Y Ω : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
  [Fintype B] [Fintype B'] [Nonempty J] [Nonempty J']
  {n L : ℕ} {g : Spectral.Grid δ L}
  {A : B → Bin n} {A' : B' → Bin n} {a : ι} {l : Pick Y} {P Q : X → Prop}
  {D₈ H₈ Z₈ R₈ : ℝ}

def Entry (g : Spectral.Grid δ L) (A : B → Bin n) (u : B → ℝ) (F : Traffic B X)
    (f : Dial n X J) (m N : ℕ) (σ D H η Z R M : ℝ) (x : X) (p : Bool → X)
    (P : X → Prop) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (z : α → X) (w : α → Word B I) (b : X) (S : Finset X),
    Corridor g A u F f m σ D H η x z w ∧
    Motion.Samples g z w (first A) u m N σ Z b b ∧ inBox g R (b-x) ∧
    away g z (gapRadius I m σ) x ∧ (S.card:ℝ) ≤ M ∧ (∀ j, arrival z w δ j ∈ S) ∧
    ∀ a, P (p a) → away g (arrival z w δ) (gapRadius I m σ) (p a)

def Exit (g : Spectral.Grid δ L) (A : B → Bin n) (u : B → ℝ) (F : Traffic B X)
    (f : Dial n X J) (m N : ℕ) (σ D H η Z R M : ℝ) (x : X) (p : Bool → X)
    (P : X → Prop) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (z : α → X) (w : α → Word B I) (b : X) (S : Finset X),
    Corridor g A u F f m σ D H η x z w ∧
    Motion.Samples g z w (first A) u m N σ Z b b ∧ inBox g R (b-x) ∧
    away g (arrival z w δ) (gapRadius I m σ) x ∧ (S.card:ℝ) ≤ M ∧ (∀ j, z j ∈ S) ∧
    ∀ a, P (p a) → away g z (gapRadius I m σ) (p a)

omit [Fintype X] in
theorem Season.join_stock (h : 𝕋₅) (hn : 𝘭₆) (R : Rules g A A' ι Y J J' Ω)
    (he : Entry g A R.u R.early (R.a a l) m N σ D₈ H₈ η Z₈ R₈ 𝘭₇ (R.x a) R.mid P)
    (hf : Exit g A' R.u' R.late (R.a' a l) m N σ D₈ H₈ η Z₈ R₈ 𝘭₇ (R.y l.y) R.mid Q)
    (hp : ∀ b, l.s = some b → P (R.mid b) ∧ Q (R.mid (!b))) :
    R.Stock m N σ D₈ H₈ η Z₈ R₈ ((m:ℝ)^4) a l := by
  obtain ⟨α,hα,z,u,b,S,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := he
  obtain ⟨α',hα',z',u',b',S',g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩ := hf
  exact ⟨α,α',hα,hα',z,u,z',u',b,b',h₁,g₁,h₂,g₂,h₃,g₃,h₄,g₄,
    fun _ => h.exclusion hn h₅ g₅ h₆ g₆ R.mid,fun c hc =>
      ⟨h₇ c (hp c hc).1,g₇ (!c) (hp c hc).2⟩⟩

end AH.Mosaic.Atlas
