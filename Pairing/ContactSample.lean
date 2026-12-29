module

public import Pairing.ContactPlane
public import Pairing.ContactBins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constructing disjoint observation sets on a nonuniform clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)
variable {K M : ℝ} {m : ℕ}

variable {d : B → ℕ} {x : X} {e : B → A}
local notation "obs" => (fun r : ℝ => period d u (elapsed u S + 2*r^2) (elapsed u S + 4*r^2))

omit [Fintype A] [NeZero L] in
theorem sample_ring (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (hm : ∀ b, u b ≤ 1)
    (hc : S ∈ cuts d) (hs : 1 ≤ σ) (hf : K ≤ slowness I * σ)
    (ht : elapsed u S + 4*σ^2 ≤ Θ) (he : Function.Injective e)
    (h : ∀ b ∈ obs σ, window (e b) = before d (d b) ∧ u b ≤ dues (e b) ∧
      (Spectral.width (g.lay.symm (site (e b) - x)):ℝ) ≤ K*σ) :
    RingAt g window site dues u S x K σ ((obs σ).image e) := by
  have hs' : 1 ≤ σ^2 := one_le_pow₀ hs
  have ha : 0 ≤ elapsed u S := sum_nonneg fun _ _ => hu _
  have hh (i) (hi : i ∈ (obs σ).image e) :
      2*σ^2 ≤ elapsed u (window i) - elapsed u S ∧
      elapsed u (window i) - elapsed u S ≤ 4*σ^2 ∧ window i ∈ cuts d ∧
      (Spectral.width (g.lay.symm (site i - x)):ℝ) ≤ K*σ := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨hb₁,hb₂⟩ := (mem_filter.mp hb).2
    rw [(h _ hb).1]
    exact ⟨(le_sub_iff_add_le'.mpr hb₁),sub_le_iff_le_add'.mpr hb₂.le,
      before_mem _ _,(h _ hb).2.2⟩
  refine ⟨hs,hf,?_,?_,fun i hi => (hh i hi).1,fun i hi => (hh i hi).2.1,
    fun i hi => (hh i hi).2.2.2⟩
  · rw [sum_image he.injOn]
    apply le_trans _ (sum_le_sum fun b hb => (h b hb).2.1)
    exact le_trans (by linarith only [hs'])
      (period_length hd hu hm (by linarith only [ha,hs']) (by linarith only [hs']) ht)
  intro i hi
  rcases cuts_ordered d _ hc _ (hh i hi).2.2.1 with h'|h'
  · exact h'
  exfalso
  linarith only [elapsed_mono hu h',(hh i hi).1,hs']

omit [Fintype A] [NeZero L] in
theorem sample_rings (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (hm : ∀ b, u b ≤ 1)
    (hc : S ∈ cuts d) (he : Function.Injective e) (r : Fin m → ℝ)
    (hr : ∀ i j, i ≠ j → 2*(r i)^2 ≤ (r j)^2 ∨ 2*(r j)^2 ≤ (r i)^2)
    (hs : ∀ j, 1 ≤ r j ∧ r j ≤ M ∧ K ≤ slowness I * r j ∧ elapsed u S + 4*(r j)^2 ≤ Θ)
    (h : ∀ j, ∀ b ∈ obs (r j), window (e b) = before d (d b) ∧ u b ≤ dues (e b) ∧
      (Spectral.width (g.lay.symm (site (e b) - x)):ℝ) ≤ K*r j) :
    hasRings g window site dues u S x K M m := by
  refine ⟨r,fun j => (obs (r j)).image e,?_,fun j => ⟨(hs j).2.1,
    sample_ring g window site dues hd hu hm hc (hs j).1 (hs j).2.2.1 (hs j).2.2.2 he (h j)⟩⟩
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  obtain ⟨b',hb',hb''⟩ := mem_image.mp hj
  obtain rfl := he hb''
  obtain ⟨hi,hi'⟩ := (mem_filter.mp hb).2
  obtain ⟨hj,hj'⟩ := (mem_filter.mp hb').2
  rcases hr i j hij with h'|h' <;> linarith only [hi,hi',hj,hj',h']

end AH.Census.Group.Heat.Motion
