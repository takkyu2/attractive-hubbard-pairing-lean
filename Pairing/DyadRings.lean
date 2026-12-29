module

public import Pairing.DyadPlace
public import Pairing.ContactSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sufficient return rings for any encounter with a regular trajectory -/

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
open Stopping

variable {h : ℕ → ℝ} {M : ℝ}

theorem squared_gap (hs : ∀ j, 1 ≤ h j) (hd : ∀ j, 2*h j ≤ h (j+1)) {i j : ℕ}
    (hl : i < j) : 2*(h i)^2 ≤ (h j)^2 := by
  have hm : Monotone h := monotone_nat_of_le_succ fun j => by linarith only [hs j,hd j]
  have hx := pow_le_pow_left₀ (by linarith only [hs i]) ((hd i).trans (hm hl)) 2
  linarith only [hx,sq_nonneg (h i)]

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x : X}
    {A : Type} (window : A → Finset B) (site : A → X) (dues : A → ℝ) {e : B → A}

theorem rhythm.rings [Nonempty I] (hr : rhythm d u h m K w) (hi : Function.Injective d)
    (hu : ∀ b, 0 ≤ u b) (hm : ∀ b, u b ≤ 1) (hc : S ∈ cuts d)
    (hs : ∀ j, 1 ≤ h j) (hd : ∀ j, 2*h j ≤ h (j+1))
    (ha : ∀ j < 2*m, h j ≤ M ∧ K+1 ≤ slowness I * h j)
    (ht : elapsed u S + 4*M^2 ≤ Θ) (hx : mileage g (z + walked δ S w - x) ≤ 1)
    (he : Function.Injective e)
    (hy : ∀ b, elapsed u S + 2 ≤ timed d u b → timed d u b ≤ elapsed u S + 4*M^2 →
      window (e b) = before d (d b) ∧ u b ≤ dues (e b) ∧
      site (e b) = z + walked δ (before d (d b)) w) :
    hasRings g window site dues u S x (K+1) M m := by
  obtain ⟨f,hf⟩ := hr S hc
  have h₀ (j) := ha _ (hf j).1
  have h₁ (j) := pow_le_pow_left₀ (zero_le_one.trans (hs _)) (h₀ j).1 2
  refine sample_rings g window site dues hi hu hm hc he (h ∘ f) ?_ ?_ ?_
  · intro i j hn
    rcases lt_or_gt_of_ne (f.injective.ne hn) with h|h
    · exact .inl (squared_gap hs hd h)
    exact .inr (squared_gap hs hd h)
  · intro j
    exact ⟨hs _,(h₀ j).1,(h₀ j).2,by dsimp; linarith only [h₁ j,ht]⟩
  intro j b hb
  obtain ⟨_,hl,hu'⟩ := mem_filter.mp hb
  dsimp only [Function.comp_apply] at hl hu'
  have hl' : elapsed u S + 2 ≤ timed d u b := by linarith only [hl,one_le_pow₀ (hs (f j)) (n := 2)]
  obtain ⟨ha,hb,he⟩ := hy b hl' (by linarith only [hu',h₁ j])
  have hst : S ⊆ before d (d b) := by
    apply (cuts_ordered d _ hc _ (before_mem d (d b))).resolve_right
    intro h
    exact (not_le.mpr (show elapsed u S < timed d u b by linarith only [hl'])) (elapsed_mono hu h)
  refine ⟨ha,hb,?_⟩
  rw [he]
  exact width_later g hst (hs _) hx ((hf j).2 _ (before_mem _ _) hst
    (sub_le_iff_le_add'.mpr hu'.le))

end AH.Census.Group.Heat.Motion
