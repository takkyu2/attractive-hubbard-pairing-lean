module

public import Pairing.TwoCost
public import Pairing.SizeWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reading a short trip on both halves from the final face -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "Θ" => ∑ b, u b
local notation "x₀" => (m:ℝ)

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

open Stopping
local notation "p₁" => (0 : I → ℝ)
local notation "r₁" => (fun _ : Dir I => (1:ℝ))
local notation "h₁" => Real.exp (-(60*x₀))
local notation "t₁" => ((24*σ^2+4*d₀)*h₁)

variable {N : Type} [Fintype N] {v : B ⊕ N → ℝ} {d' : N → ℕ}
    {P : Word B I → Prop} {Q : Word N I → Prop} {b : ℝ}

theorem restricted_equiv {J : Type} [Fintype J] (e : J ≃ Word B I) (P : Word B I → Prop) :
    restricted r₁ u P = ∑ j, if P (e j) then law r₁ u (e j) else 0 :=
  (Equiv.sum_comp e (fun w => if P w then law r₁ u w else 0)).symm

theorem split_failure (hv : ∀ i, 0 ≤ v i)
    (hp : restricted r₁ (v ∘ Sum.inl) (fun w => ¬P w) ≤ E)
    (hq : restricted r₁ (v ∘ Sum.inr) (fun w => ¬Q w) ≤ F) :
    restricted r₁ v (fun w => ¬(P (w ∘ Sum.inl) ∧ Q (w ∘ Sum.inr))) ≤ E+F := by
  apply le_trans _ (joint_failure (fun _ => hv _) (fun _ => hv _) hp hq)
  unfold squareMean
  rw [restricted_equiv (Equiv.sumArrowEquivProdArrow B N (Option (Dir I))).symm,
    Fintype.sum_prod_type]
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  have he : law r₁ v (Sum.elim m n) =
      Heat.run (v ∘ Sum.inl) p₁ m * Heat.run (v ∘ Sum.inr) p₁ n := by
    rw [← plain,← plain]; simp [law,Fintype.prod_sum_type]
  change (@ite ℝ (¬(P m ∧ Q n)) (Classical.propDecidable _) (law r₁ v (Sum.elim m n)) 0) ≤ _
  rw [he]
  by_cases hh : ¬(P m ∧ Q n) <;> simp [hh,Function.comp_def]

theorem complete_cut (d : B → ℕ) : univ ∈ cuts d := by
  refine mem_filter.mpr ⟨mem_univ _,univ.sup d+1,?_⟩
  ext b
  simp only [before,mem_filter,mem_univ,true_and,true_iff]
  exact Nat.lt_succ_of_le (le_sup (mem_univ b))

def shortTrip (d : B → ℕ) (R : ℝ) (w : Word B I) :=
  ∀ S ∈ cuts d, ∀ i, |(lifted S w i:ℝ)| ≤ R

theorem trip_tail (hu : ∀ b, 0 ≤ u b) (hs : 1 ≤ σ) (ht : Θ ≤ 4*σ^2)
    (d : B → ℕ) (b : ℝ) :
    restricted r₁ u (fun w => ¬shortTrip d (b*σ) w) ≤ 2*d₀*Real.exp (8-b) := by
  have hh : 0 < σ := zero_lt_one.trans_le hs
  have hp (i : I) : |p₁ i| ≤ 1/2 := by simp
  rw [← zero_drift]
  refine le_trans ?_ ((wide hp (by positivity : 0 ≤ 1/σ) ((div_le_one hh).mpr hs)
    hu (cuts_ordered d) (fun S _ => (elapsed_le hu S).trans ht) (b*σ)).trans_eq ?_)
  · apply restricted_le (drift_nn hp) hu
    intro w hw
    unfold shortTrip at hw
    push Not at hw
    obtain ⟨S,hS,i,hi⟩ := hw
    exact ⟨S,hS,i,by simpa [dev] using hi.le⟩
  unfold tail
  congr 2
  field_simp
  ring

theorem long_trip (hv : ∀ i, 0 ≤ v i) (hs : 1 ≤ σ)
    (ht : (∑ x, v (.inl x)) ≤ 4*σ^2) (ht' : (∑ y, v (.inr y)) ≤ 4*σ^2)
    (d : B → ℕ) (d' : N → ℕ) (b : ℝ) :
    restricted r₁ v (fun w => ¬(shortTrip d (b*σ) (w ∘ Sum.inl) ∧
        shortTrip d' (b*σ) (w ∘ Sum.inr))) ≤ 4*d₀*Real.exp (8-b) := by
  exact (split_failure hv (trip_tail (fun _ => hv _) hs ht d b)
    (trip_tail (fun _ => hv _) hs ht' d' b)).trans_eq (by ring)

end AH.Census.Group.Heat.Motion
