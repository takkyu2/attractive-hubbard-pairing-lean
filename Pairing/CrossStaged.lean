module

public import Pairing.CrossSlots
public import Pairing.CrossPrice
import Mathlib.Tactic.Positivity

/-! # Trace payment for any disjoint pair of lists of fields -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel Wire Filter Topology

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N k m : ℕ} {δ : I → X} {t U μ β : ℝ} {i : I} {F : Fin N → Single X}
  {κ : Type} [Fintype κ] {x y : κ → X} {v w : κ → Fin N}
local notation "Z₀" => Z δ t U μ β

def stageBudget (δ : I → X) (t U μ β : ℝ) (i : I) (N : ℕ) :=
  ∀ (k : ℕ) (v w : Fin k → Fin N) (x y : Fin k → X) (F : Fin N → Single X),
    Fields F v x w y → (staged δ t U μ β i F).trace ≤ (2*Z δ t U μ β) * 16^k

theorem stage_budget (δ : I → X) (t U μ β : ℝ) (i : I) :
    ∀ᶠ N in atTop, ∀ m : ℕ, N = m+m → stageBudget δ t U μ β i N := by
  filter_upwards [field_prices δ t U μ β i,eventually_gt_atTop (0:ℕ)]
    with N hp hn m he k v w x y F hf
  obtain ⟨hb,hm⟩ := hp m he
  let S := slots v ∪ slots w
  let p (j : Fin N) : ℝ := if j ∈ S then 4 else 1
  have hP : ∏ j, p j ≤ 16^k := by
    have hcard : S.card ≤ k+k := (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
    unfold p
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,
      show (16:ℝ) = 4*4 by norm_num,mul_pow,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hz := Z_pos δ t U μ β
  refine (priced_ordered (p := p) he (by omega)
    (fun j => by unfold p; split <;> positivity) ?_).trans (mul_le_mul_of_nonneg_left hP
    (by positivity : 0 ≤ 2*Z δ t U μ β))
  intro j
  by_cases hj : j ∈ S
  · rw [show p j = 4 from ite_eq_left hj]
    apply hm
    rcases mem_union.mp hj with h|h
    · obtain ⟨l,_,rfl⟩ := mem_image.mp h
      rw [hf.create]
      exact (f_bound _).transp
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    rw [hf.destroy]
    exact f_bound _
  rw [show p j = 1 from ite_eq_right hj,hf.otherwise j hj,twin_one,mul_one]
  exact hb

theorem stageBudget.pay (h : stageBudget δ t U μ β i N)
    (hv : Function.Injective v) (hw : Function.Injective w) (hd : ∀ j l, v j ≠ w l)
    (x y : κ → X) :
    crossings δ t U μ β i v w x y ≤ (2*Z₀) * 16^Fintype.card κ := by
  let e := (Fintype.equivFin κ).symm
  obtain ⟨a,ha⟩ := sort_times (hv.comp e.injective)
  obtain ⟨b,hb⟩ := sort_times (hw.comp e.injective)
  obtain ⟨F,hF⟩ := place_fields ha hb (fun _ _ => hd _ _) (x ∘ e ∘ a) (y ∘ e ∘ b)
  rw [← crossings.rename hw (a.trans e) (b.trans e)]
  exact le_trans (le_of_eq (cut_total δ t U μ β i hF.up hF.down hF.apart hF.create hF.destroy
    hF.otherwise)) (h _ _ _ _ _ _ hF)

end AH.Sweep
