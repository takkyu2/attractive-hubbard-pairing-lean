module

public import Pairing.WeightedPin
public import Pairing.PartitionEnergy
public import Pairing.PairForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring a localized energy without charging a surface term -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Effective Tensor Copy Block

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] [Fintype I]
  {δ : I → X} {ε : I → Y} {f : Y → X} {p q g : X → ℝ}
  {A : Op X} {C : Iso X Y} {ν : ℝ} {w : Arc X I → ℝ} {a : X → ℝ}

structure SmoothPatch (δ : I → X) (ε : I → Y) (f : Y → X) (p q g : X → ℝ) : Prop where
  inj : Function.Injective f
  unit : ∀ x, (p x)^2 + (q x)^2 = 1
  out : ∀ x ∉ Set.range f, p x = 0 ∧ q x = 1
  seam : ∀ y i, f (y+ε i) = f y + δ i ∨ p (f y) = 0 ∧ p (f (y+ε i)) = 0
  loss : ∀ x i, bend p q x (x+δ i) ≤ g x ∧ bend p q x (x+δ i) ≤ g (x+δ i)

variable (h : SmoothPatch δ ε f p q g) (ha : A.IsSymm) (β : ℝ)
include h ha

theorem patch_expense :
    ev A β (expense ε f p) ≤ ∑ e : X × I, ev A β (grad p e.1 (tail δ e)) := by
  rw [expense,ev_sum,Fintype.sum_prod_type,sum_comm (s := (univ : Finset X))]
  apply sum_le_sum
  intro i _
  rw [ev_sum]
  have hv (y : Y) : ev A β (grad p (f y) (f (y+ε i))) ≤ ev A β (grad p (f y) (f y+δ i)) := by
    rcases h.seam y i with he|⟨h₁,h₂⟩
    · rw [he]
    apply le_trans _ (grad_nn ha ..)
    simp [grad,h₁,h₂,ev]
  apply (sum_le_sum (fun y _ => hv y)).trans
  let B := fun x => ev A β (grad p x (x+δ i))
  have he : ∑ y, B (f y) = ∑ x ∈ univ.image f, B x := (sum_image h.inj.injOn).symm
  rw [show (∑ y, ev A β (grad p (f y) (f y+δ i))) = ∑ y, B (f y) from rfl,he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => grad_nn ha ..

omit h ha [Fintype Y] [AddCommGroup Y] in
theorem edge_sum (δ : I → X) (F : X → ℝ) :
    ∑ e : X × I, (F e.1 + F (tail δ e)) = 2*Fintype.card I * ∑ x, F x := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [tail,sum_add_distrib,show ∀ i, ∑ x, F (x+δ i) = ∑ x, F x from
    fun i => Equiv.sum_comp (Equiv.addRight (δ i)) F,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Fintype Y] in
theorem patch_cost :
    ∑ e : X × I, bend p q e.1 (tail δ e) * (pop A β e.1 + pop A β (tail δ e)) ≤
      2*Fintype.card I * ∑ x, g x * pop A β x := by
  rw [← edge_sum δ (fun x => g x * pop A β x)]
  apply sum_le_sum
  rintro ⟨x,i⟩ _
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.loss x i).1 (pop_nn ha β _))
    (mul_le_mul_of_nonneg_right (h.loss x i).2 (pop_nn ha β _))

variable (hc : Divider f p q C) (hw : Mild ν w a)
include hc hw

theorem patch_diffusion (hδ : Simple δ) (hv : ν ≤ 1) :
    ev A β (expense ε f p) - 2*Fintype.card I * (∑ x, g x * pop A β x) ≤
      ev A β (diffusion δ w) - ev A β (front C (diffusion δ w)) := by
  apply (sub_le_sub (patch_expense h ha β) (patch_cost h ha β)).trans
  simp only [diffusion,map_sum,map_smul,ev_sum,ev_smul]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_sub]
  exact partition_bond ha β hc h.unit (ends δ hδ e) (hw.lo e) (hw.top hv e)

theorem patch_well (hd : Fintype.card I ≤ 3) (hv : 0 ≤ ν) :
    -3*ν * ev A β (content f p) ≤
      ev A β (well (drift δ w a)) - ev A β (front C (well (drift δ w a))) := by
  have he : ev A β (content f p) = ∑ x, (p x)^2 * pop A β x := by
    have hf := range_sum h.inj (fun x => (p x)^2 * pop A β x)
    simp only [content,ev_sum,ev_smul]
    change (∑ y, (p (f y))^2 * pop A β (f y)) = _
    rw [← hf]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    rename_i hx
    simp [(h.out x hx).1]
  rw [he,Finset.mul_sum]
  simp only [well,map_sum,map_smul,hc.double_outer,ev_sum,ev_smul]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have hp := pop_nn ha β x
  have hu : (q x)^2 = 1-(p x)^2 := by linarith only [h.unit x]
  change -3*ν*((p x)^2 * pop A β x) ≤
    drift δ w a x * pop A β x - drift δ w a x * ((q x)^2 * pop A β x)
  rw [hu]
  exact (mul_le_mul_of_nonneg_right (drift_lo δ hw hd hv x)
    (mul_nonneg (sq_nonneg _) hp)).trans_eq (by ring)

end AH.Split
