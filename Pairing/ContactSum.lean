module

public import Pairing.Contact
public import Pairing.DriftCount
public import Pairing.Quantitative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The sum of the physical one-site and two-site expressions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

local notation "𝕃" => lane δ t U μ β T A
variable {s d : σ} {p q : Bool} {a b : Strip X I N}
  {l : Index X I} {u : Fin N}
  (h : Tiled (finePins I T) (lines δ t U μ β T) A)
  (ha : A s = .quiet a p) (hb : A d = .quiet b q)
  (hd : Simple δ)

local notation "fullAt" => (fun z => Piece.full (P z))
local notation "holdsAt" => stayBill (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt
local notation "backAt" => returns (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt

theorem lane_empty (hc : (P s).charged = true ∨ (P d).charged = true) :
    𝕃 s d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hh,he,hf⟩ := mem_filter.mp hi
  change (ys i).1 = s at he
  change (xs i).1 = d at hf
  obtain ⟨ha',hb'⟩ := (mem_filter.mp hh).2
  rw [he] at hb'
  rw [hf] at ha'
  rcases hc with hc|hc <;> simp_all

include h hd

theorem all_chemical (hu : |μ+U/2| ≤ t) (s : σ) :
    |holdsAt s - dt N * β * (μ+U/2) * diagonalTime I T (A s)| ≤
      ((𝕃 s s).card : ℝ) * (dt N * β * t)^2 / 2 := by
  cases he : A s with
  | quiet a p =>
    rw [← he,mul_div_assoc]
    exact chemical_error h he hd hu
  | move a b =>
    have hf : (P s).full = false := by rw [pieces,he]; rfl
    simp only [stayBill,hf,Bool.false_eq_true,ite_false,diagonalTime,mul_zero,sub_zero,abs_zero]
    positivity

theorem all_exchange (s d : σ) :
    |backAt s d - (dt N * β * t)^2 / 2 * contact δ T (A s) (A d)| ≤
      ((𝕃 s d).card : ℝ) * (dt N * β * t)^2 / 2 := by
  by_cases he : (P s).charged = true ∨ (P d).charged = true
  · have hf : contact δ T (A s) (A d) = 0 := by
      unfold pieces at he
      cases ha : A s <;> cases hb : A d <;> rw [ha,hb] at he <;>
        simp_all only [Placed.tile,Piece.charged,Bool.false_eq_true,or_self,contact]
    change |(if (P d).full = true ∧ (P s).full = false then ∑ i ∈ 𝕃 s d, ∑ j ∈ 𝕃 d s,
      if i < j then wt i * wt j else 0 else 0) - _| ≤ _
    rw [lane_empty he,hf]
    simp
  rw [not_or] at he
  obtain ⟨a,p,ha⟩ : ∃ a p, A s = .quiet a p := by
    cases hh : A s with
    | quiet a p => exact ⟨a,p,rfl⟩
    | move a b => exact (he.1 (by rw [pieces,hh]; rfl)).elim
  obtain ⟨b,q,hb⟩ : ∃ b q, A d = .quiet b q := by
    cases hh : A d with
    | quiet b q => exact ⟨b,q,rfl⟩
    | move a b => exact (he.2 (by rw [pieces,hh]; rfl)).elim
  rw [mul_div_assoc]
  exact exchange_error h ha hb hd

variable [Fintype σ]

theorem contact_sum (hu : |μ+U/2| ≤ t) :
    |Wick.Clock.drift P xs ys wt (calm Λ A) - mainCost δ t U μ β T A| ≤
      charge I t β (spread I T A univ) * (dt N * β * t) := by
  have hh := combine_drift (calm Λ A) (fun i => (xs i).1) (fun i => (ys i).1) fullAt wt
    (dt N * β * t) (fun s => dt N*β*(μ+U/2)*diagonalTime I T (A s))
    (fun s d => (dt N*β*t)^2/2 * contact δ T (A s) (A d)) (all_chemical h hd hu)
      (all_exchange h hd)
  simp only [← mul_sum] at hh
  refine hh.trans ?_
  rw [charge,mul_assoc _ (dt N*β*t),← sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size h)) (sq_nonneg _)

end AH.Sweep.Panel
