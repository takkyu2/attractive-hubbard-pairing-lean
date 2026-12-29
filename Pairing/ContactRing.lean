module

public import Pairing.ContactReach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Each disjoint diffusive window contributes a constant to the planar visit time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable {K M : ℝ} {m : ℕ}

structure RingAt (u : B → ℝ) (S : Finset B) (x : X) (K σ : ℝ) (Y : Finset A) : Prop where
  large : 1 ≤ σ
  far : K ≤ slowness I * σ
  weight : σ^2 ≤ ∑ i ∈ Y, dues i
  forward : ∀ i ∈ Y, S ⊆ window i
  start : ∀ i ∈ Y, 2*σ^2 ≤ elapsed u (window i) - elapsed u S
  stop : ∀ i ∈ Y, elapsed u (window i) - elapsed u S ≤ 4*σ^2
  close : ∀ i ∈ Y, (Spectral.width (g.lay.symm (site i - x)):ℝ) ≤ K*σ

def hasRings (u : B → ℝ) (S : Finset B) (x : X) (K M : ℝ) (m : ℕ) :=
  ∃ (σ : Fin m → ℝ) (Y : Fin m → Finset A),
    (Set.univ : Set (Fin m)).PairwiseDisjoint Y ∧
      ∀ j, σ j ≤ M ∧ RingAt g window site dues u S x K (σ j) (Y j)

local notation "a₀" => nearMass I (K+1)
variable {a : Log B I}

omit [Fintype A] in
theorem ring_pay (h₂ : d₁ = 2) (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (ha : ∀ i, 0 ≤ dues i)
    (hM : M ≤ L) (hm : mesh I u ≤ α₀/(4*M^d₁)) (hd : ∀ i, 8*M*|p i| ≤ 1)
    {Y : Finset A} (hs : σ ≤ M) (h : RingAt g window site dues u a.1 (walked δ a.1 a.2) K σ Y) :
    a₀ ≤ ∑ i ∈ Y, dues i * later δ (drift p) u a (window i) (site i) := by
  have hσ := zero_lt_one.trans_le h.large
  have he : mesh I u ≤ α₀/(4*σ^d₁) := hm.trans (div_le_div_of_nonneg_left
    (floor_pos I).le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hs _) (by norm_num)))
  have hδ (i) : 8*σ*|p i| ≤ 1 := by
    linarith only [hd i,mul_le_mul_of_nonneg_right hs (abs_nonneg (p i))]
  apply le_trans _ (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (later_low g hp hu hl h.large (hs.trans hM) h.far he hδ (h.forward i hi)
      (h.start i hi) (h.stop i hi) (site i) (h.close i hi)) (ha i))
  rw [← Finset.sum_mul,h₂]
  exact (mul_div_cancel₀ a₀ (by positivity : σ^2 ≠ 0)).symm.le.trans
    (mul_le_mul_of_nonneg_right h.weight (div_nonneg (near_pos I _).le (sq_nonneg _)))

theorem many_returns (h₂ : d₁ = 2) (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (ha : ∀ i, 0 ≤ dues i)
    (hM : M ≤ L) (hm : mesh I u ≤ α₀/(4*M^d₁)) (hd : ∀ i, 8*M*|p i| ≤ 1)
    (h : hasRings g window site dues u a.1 (walked δ a.1 a.2) K M m) :
    (m:ℝ)*a₀ ≤ returns window site dues δ (drift p) u a := by
  obtain ⟨σ,Y,hy,hY⟩ := h
  have hh (j) := ring_pay g window site dues h₂ hp hu hl ha hM hm hd (hY j).1 (a := a) (hY j).2
  have he := sum_le_sum (s := univ) fun j _ => hh j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_biUnion (by simpa using hy)] at he
  exact he.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    mul_nonneg (ha i) (later_nn (drift_nn hp) hu _ _ _))

end AH.Census.Group.Heat.Motion
