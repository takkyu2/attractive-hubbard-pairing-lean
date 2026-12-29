module

public import Pairing.PileIsolation
public import Pairing.QuietBill
import Mathlib.Tactic.Ring

/-! # Exact additivity of the time and one-sided contact terms of removal -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth N (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => row A
local notation "𝒰" => collect E

theorem unrelated (hg : apart δ V) (hi : inside V A) {i : σ c} {j : σ b}
    (hne : c ≠ b) : contact δ T (A c i) (A b j) = 0 := by
  have h₁ := (hi c i).1
  have h₂ := (hi b j).1
  cases he : A c i with
  | move => rfl
  | quiet a p =>
    cases he' : A b j with
    | move => cases p <;> rfl
    | quiet d q =>
      rw [he] at h₁
      rw [he'] at h₂
      have hn : ¬nextTo δ a.site d.site := fun hh => hne (hg c b _ h₁ _ h₂ hh)
      cases p <;> cases q <;> simp [contact,hn]

variable [Fintype C] [∀ c, Fintype (σ c)]

omit [AddCommGroup X] [∀ c, Fintype (σ c)] in
theorem removed_time :
    removedTime I T 𝒜 𝒰 = ∑ c, removedTime I T (A c) (E c) := by
  rw [removedTime,Bundle.collect,sum_sigma]
  rfl

theorem removed_contact (hg : apart δ V) (hi : inside V A) :
    removedContact δ T 𝒜 𝒰 = ∑ c, removedContact δ T (A c) (E c) := by
  rw [removedContact,Bundle.collect,sum_sigma]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma,sum_eq_single c]
  · rfl
  · exact fun b _ hn => sum_eq_zero (fun _ _ => unrelated hg hi hn)
  simp

def toll (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    {ι : Type} [Fintype ι] (D : ι → Placed (Depth N (width X I)) X) (F : Finset ι) :=
  2*(dt N*β*(μ+U/2))*removedTime I T D F + (dt N*β*t)^2*removedContact δ T D F

theorem toll_sum (hg : apart δ V) (hi : inside V A) :
    toll δ t U μ β T 𝒜 𝒰 = ∑ c, toll δ t U μ β T (A c) (E c) := by
  unfold toll
  rw [removed_time,removed_contact hg hi,mul_sum,mul_sum,sum_add_distrib]

omit [∀ c, Fintype (σ c)] in
theorem volume :
    ∏ j ∈ 𝒰, (pieces Λ 𝒜 j).volume^2 =
      ∏ c, ∏ j ∈ E c, (pieces Λ (A c) j).volume^2 := by
  rw [Bundle.collect,prod_sigma]
  rfl

end AH.Sweep.Panel.Collection
