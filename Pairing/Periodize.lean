module

public import Pairing.Sandwich
public import Pairing.BlockNumber
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Translating a pinning box inside a second periodic box

No translation invariance of the state is used. The embedding f is
arbitrary, so wrap-around bonds are counted in the right hand side.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Block
open GibbsTrace Spectral

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype I]
  {f : Y → X} {δ : I → Y} {L w : ℕ} [NeZero w]
  (g : Grid δ L) {A : Op X} (ha : A.IsSymm) (β : ℝ) (C : Op X)

def cost (δ : I → Y) (f : Y → X) : Op X :=
  ∑ i, ∑ x, pairGrad (f x) (f (x+δ i))

theorem cost_pos (A : Op X) (ha : A.IsSymm) (β : ℝ) (C : Op X) (δ : I → Y) (f : Y → X) :
    0 ≤ state A β C (cost δ f) := by
  simp only [cost,state_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => state_square ha β C _

include ha

omit [Fintype I] in
theorem average_edge (f : Y → X) (i : I) (z : Torus I (2*w)) :
    (∑ y, state A β C (pairGrad (f (y+g.tile (z+axis (2*w) i))) (f (y+g.tile z)))) ≤
      ∑ x, state A β C (pairGrad (f x) (f (x+δ i))) := by
  let h (x : Y) := state A β C (pairGrad (f x) (f (x+δ i)))
  have he (u : Y) : (∑ y, h (y+u)) = ∑ x, h x := Equiv.sum_comp (Equiv.addRight u) h
  rcases g.tile_edge z i with e|e|e
  · rw [e]
    apply sum_le_sum
    intro x _
    simpa only [h,state,pairGrad,sub_self,transpose_zero,zero_mul,mul_zero,ev,trace_zero]
      using (show 0 ≤ h x from state_square ha β C _)
  · simp only [e,← add_assoc,pairGrad_symm (f (_+δ i)) _]
    exact (he _).le
  simp only [e,← add_assoc]
  exact (he _).le

variable (hf : Function.Injective f)
include hf g

theorem average (hw : w ≤ L) :
    (w:ℝ)^Fintype.card I * state A β C (count f) ≤
      Fintype.card Y * state A β C 1 + (w:ℝ)^Fintype.card I * resistance I (2*w) *
        ((2*(w:ℝ))^Fintype.card I * state A β C (cost δ f)) := by
  let F (y : Y) (z : Torus I (2*w)) := f (y+g.tile z)
  let u := place (I := I) (w := w) (2*w)
  have hu (y : Y) : Function.Injective (F y ∘ u) := by
    intro a b h
    apply g.sites_inj hw
    simpa only [F,u,Function.comp_apply,g.tile_place,hf.eq_iff,add_right_inj] using h
  have he := sum_le_sum (s := univ) fun y _ => pin ha β C (F y) u (hu y)
  have en (a : Box I w) :
      (∑ y, state A β C (pair (F y (u a)) (F y (u a)))) = state A β C (count f) := by
    rw [count,state_sum]
    exact Equiv.sum_comp (Equiv.addRight (g.tile (u a)))
      (fun x => state A β C (pair (f x) (f x)))
  have hc : Fintype.card (Box I w) = w^Fintype.card I := by simp [Box]
  rw [sum_comm,sum_add_distrib,← Finset.mul_sum] at he
  simp only [en,sum_const,card_univ,nsmul_eq_mul,hc,Nat.cast_pow] at he
  apply he.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (resistance_nonneg ..))
  rw [sum_comm]
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun z _ =>
    average_edge g ha β C f i (z : Torus I (2*w))
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,torus_card,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat] at ht
  simp only [cost,state_sum]
  apply le_trans _ ht
  unfold F
  apply le_of_eq
  exact sum_congr rfl fun i _ => sum_comm

theorem block_pin (hw : w ≤ L) :
    state A β C (count f) ≤
      Fintype.card Y / (w:ℝ)^Fintype.card I * state A β C 1 +
      resistance I (2*w) * (2*(w:ℝ))^Fintype.card I * state A β C (cost δ f) := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have h := average g ha β C hf hw
  field_simp
  linarith only [h]

end AH.Block
