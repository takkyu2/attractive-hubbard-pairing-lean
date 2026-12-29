module

public import Pairing.TurnCost
public import Pairing.WatchCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The two contact tests on the first half seen from an endpoint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "b₂" => watch d u a
variable {D E F G : ℝ}

structure Stem (u : B → ℝ) (p : I → ℝ) (L : ℕ) (a R q σ : ℝ) : Prop where
  drift : ∀ i, |p i| ≤ 1/2
  rate : 0 ≤ q
  rate_le : q ≤ 1
  nonneg : ∀ b, 0 ≤ u b
  fine : ∀ b, 2*(Fintype.card I:ℝ)*u b ≤ 1
  step : ∀ b, u b ≤ 1
  size : 0 < σ
  period : σ ≤ L
  initial : 4 ≤ a
  short : a ≤ (∑ b, u b)/2
  margin : 4*σ^2 ≤ ∑ b, u b
  total : (∑ b, u b) ≤ 4*(L:ℝ)^2
  center : ∀ i, 2*a*|p i| ≤ R

structure Rings (u : B → ℝ) (p : I → ℝ) (L : ℕ) (h : ℕ → ℝ) (m : ℕ) (K M : ℝ) : Prop where
  two : Fintype.card I = 2
  scale : M ≤ L
  fine : mesh I u ≤ floorMass I/(4*M^Fintype.card I)
  slow : ∀ i, 8*M*|p i| ≤ 1
  long : 8*M^2 ≤ ∑ b, u b
  count : 0 < m
  unit : ∀ j, 1 ≤ h j
  gap : ∀ j, 2*h j ≤ h (j+1)
  fit : ∀ j < 2*m, h j ≤ M ∧ K+1 ≤ slowness I * h j

variable (s : Stem u p L a R q σ) {J₀ : ℝ}
local notation "B₀" => penalty δ u p y (checkedHalf z₀ v δ d u a R)
local notation "F₀" => tail I a q R * (8/σ)^d₁
local notation "Q₀" => (8/σ)^d₁

include s

omit [NeZero L] in
theorem Stem.times (hS : S ∈ b₂) :
    S ∈ cuts d ∧ a ≤ elapsed u S ∧ 2*σ^2 ≤ Θ - elapsed u S := by
  obtain ⟨hs,ha,ht⟩ := mem_filter.mp hS
  exact ⟨hs,ha,by linarith only [ht,s.margin]⟩

omit [NeZero L] in
theorem Stem.start : 2*σ^2 ≤ Θ-a := by linarith only [s.margin,s.short]

theorem listed_half (hz : spacedStart g z₀ v d u a R)
    (hv : ∀ j, paced d u J₀ (v j)) :
    B₀ (F₀ + (∑ j, listed g d u a J₀ p (z₀ j) (v j)) / Real.exp (-(2*d₀)*1)*Q₀) :=
  half_cost g z₀ v s.drift s.rate s.rate_le s.nonneg s.fine s.size s.period s.start s.center hz
    (listed_contact g z₀ v s.drift s.nonneg s.fine s.size s.period (fun _ hs => s.times hs)
      s.initial s.total hv y)

theorem planar_half [Nonempty I] (t : Rings u p L h m K M)
    (hd : Function.Injective d) (hz : spacedStart g z₀ v d u a R)
    (hv : ∀ j, rhythm d u h m K (v j)) :
    B₀ (F₀ + (∑ j, wake g d u a p (z₀ j) (v j)) / (m * nearMass I (K+1+1))*Q₀) := by
  apply half_cost g z₀ v s.drift s.rate s.rate_le s.nonneg s.fine s.size s.period s.start s.center hz
  apply le_trans (planar_clash g z₀ v s.drift s.nonneg y)
  refine group_contact g z₀ v t.two s.drift s.nonneg s.fine t.scale t.fine t.slow
    s.size s.period ?_ s.initial s.total hd s.step t.count t.unit t.gap t.fit hv y
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := s.times hs
  exact ⟨h₁,h₂,h₃,by linarith only [(mem_filter.mp hs).2.2,t.long]⟩

end AH.Census.Group.Heat.Motion
