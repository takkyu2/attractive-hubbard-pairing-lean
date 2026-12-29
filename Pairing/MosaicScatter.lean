module

public import Pairing.MosaicVolume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Families of separated physical regions for a joint scan or moment estimate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]
local notation "π₂" => A.locate g o (4*w)

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "x₀" => (m:ℝ)
local notation "a₀" => (w:ℝ)
local notation "𝑎₄" => area π₂ d'
local notation "𝑤₄" => (Mesh L n (4*w))
local notation "𝑑₄" => Fintype.card I

open Records Census.Group GibbsTrace
variable {t U μ β ν p a : ℝ} {i : I} {N : ℕ} {P : Record X N → C → Prop}
local notation "Z₀" => samples δ t U μ β i N
local notation "m₀" => ScaledMass δ t U μ β i N
local notation "𝓦" => original δ t U μ β i
local notation "𝓩" => Z δ t U μ β
local notation "𝑲" => (bulk B (K+1)*x₀^2)

structure Scatter {J : Type} (δ : I → X) (V : J → Finset X) (q : ℝ) : Prop where
  live : ∀ i, (V i).Nonempty
  small : ∀ i, ((V i).card:ℝ) ≤ q
  apart : Collection.apart δ V
  disj : ∀ i j, i ≠ j → Disjoint (V i) (V j)

variable [Fintype C]
theorem scatter (h : 𝑤₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hdim : 𝑑₄ ≤ 3) (hm : 1 ≤ x₀) (hr : r ≤ K+pad m)
    (hs : farSet d' r S) : Scatter δ (fun c : ↥S => 𝑎₄ r c.val) (𝑲*a₀^𝑑₄) :=
  ⟨fun _ => A.area_live g o h hd _ _,fun _ => A.region_size g o h hg hdim hm hr _,
    A.regions_apart g o h hd hi hs,regions_disjoint hd hs⟩

omit [NeZero L] [NeZero w] in
theorem batch (hm : m₀) (ha : 1 ≤ 2*a) (hp : 0 ≤ p)
    (raw : ∀ S : Finset C, S.Nonempty → farSet d r S →
      ∑ T ∈ univ.filter (fun T => ∀ c ∈ S, P T c), 𝓦 T ≤ a*𝓩*p^S.card) :
    UniformTest ((Z₀).law hm.positive) d r P (2*a*p) := by
  intro S hs
  by_cases hS : S.Nonempty
  · exact hm.joint _ (card_pos.mpr hS) ha hp (raw S hS hs)
  have : S = ∅ := not_nonempty_iff_eq_empty.mp hS
  subst S
  simp [bit,QXY.Ray.Mean.const]

end Atlas

end AH.Mosaic
