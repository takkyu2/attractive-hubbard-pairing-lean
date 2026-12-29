module

public import Pairing.DyadSwap
import Mathlib.Tactic.Positivity

/-! # Product moment bounds for disjoint pieces of a subprobability -/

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
open Stopping

variable {A : Type} {s : Finset A} {D : A → Finset B} {F : A → Word B I → ℝ}

theorem mean_nn (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) {f : Word B I → ℝ}
    (hf : ∀ w, 0 ≤ f w) : 0 ≤ mean r u f :=
  sum_nonneg fun w _ => mul_nonneg (law_nn hr hu w) (hf w)

omit [Fintype B] in
theorem quiet_nn (hu : ∀ b, 0 ≤ u b) (S : Finset B) (b : B) : 0 ≤ quiet S u b := by
  unfold quiet; split; exact le_rfl; exact hu b

theorem tensor (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hf : ∀ i ∈ s, depends (D i) (F i))
    (hn : ∀ i ∈ s, ∀ w, 0 ≤ F i w)
    (hp : ∀ i ∈ s, ∀ v, (∀ b, 0 ≤ v b) → (∀ b ∈ D i, v b = u b) → mean r v (F i) ≤ K) :
    mean r u (fun w => ∏ i ∈ s, F i w) ≤ K^s.card := by
  induction s using Finset.induction_on generalizing u with
  | empty => simpa [mean] using law_le hr hu
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    have h₀ : i ∈ insert i s := mem_insert_self ..
    have ht (j) (hj : j ∈ s) : Disjoint (D i) (D j) :=
      hd i h₀ j (hs j hj) (fun e => hi (e.symm ▸ hj))
    have hg : depends (D i)ᶜ (fun w => ∏ j ∈ s, F j w) :=
      fun w z e => prod_congr rfl fun j hj => hf j (hs j hj) w z fun b hb =>
        e b (mem_compl.mpr (fun h => disjoint_left.mp (ht j hj) h hb))
    have h₁ := hp i h₀ _ (quiet_nn hu (D i)ᶜ) (fun b hb => by simp [quiet,hb])
    have h₂ := ih (quiet_nn hu (D i)) (fun j hj k hk => hd j (hs j hj) k (hs k hk))
      (fun j hj => hf j (hs j hj)) (fun j hj => hn j (hs j hj)) (by
        intro j hj v hv he
        refine hp j (hs j hj) _ hv fun b hb => ?_
        rw [he b hb,quiet,ite_eq_right (fun h => disjoint_left.mp (ht j hj) h hb)])
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    rw [mean_split (hf i h₀) hg]
    exact mul_le_mul h₁ h₂ (mean_nn hr (quiet_nn hu _)
      (fun w => prod_nonneg fun j hj => hn j (hs j hj) w))
      ((mean_nn hr (quiet_nn hu _) (hn i h₀)).trans h₁)

end AH.Census.Group.Heat.Motion
