module

public import Pairing.GroupBalanced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time-dependent moment tests with simultaneous local probes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [Fintype I]
  [AddCommGroup X] (e : J ↪ X) (δ : I → X) (F : J → C)
  {n : ℕ} (S : Finset (Coord n)) (a b g : ℝ) (k : Coord n → C → ℝ)
  (M : ℕ)

def test (z : State J n) :=
  ∏ i ∈ S, factor F a g (dt (side n)) (k i) (z (i-1)) (z i)

def edge (i : Coord n) : Op J :=
  if i ∈ S then inside e δ F a b g (dt (side n)) (k i)
  else Matrix.of (fun z w => pause S z w i)

def totalCost (τ : ℝ) :=
  (Fintype.card (Fock J):ℝ) * (Real.exp (dt (side n) *
    ((∑ i ∈ S, effort (I := I) F (k i) M)*τ)) * (4*Fintype.card (Fock J))^(border S).card)

theorem path_identity (z : State J n) :
    test F S a g k z * (∏ i, billAt e S δ (z (i-1)) (z i) a b (slack a b) (dt (side n)) i) =
    ∏ i, edge e δ F S a b g k i (z (i-1)) (z i) := by
  have h : test F S a g k z = ∏ i, if i ∈ S then
      factor F a g (dt (side n)) (k i) (z (i-1)) (z i) else 1 := by
    rw [prod_ite_mem,univ_inter,test]
  rw [h,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [billAt,h,edge,inside]

variable {F M a b g k}

theorem test_pos (z : State J n) (a : ℝ) (hg : 0 < g) (hk : ∀ i c, 0 < k i c) :
    0 < test F S a g k z :=
  prod_pos fun i _ => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (charge_pos F _ _ hg (hk i))

theorem local_change (z : State J n) (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b-1) (hg : 0 < g) (hk : ∀ i c, 0 < k i c)
    (f : Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hf : ∑ R, f R ^ 2 * clocks S a z R ≤ (v * test F S a g k z)^2) :
    (∑ R, f R * ∏ i, ticket e S δ (z (i-1)) (z i) a b (slack a b) (dt (side n)) i (R i)) ≤
      v * ∏ i, edge e δ F S a b g k i (z (i-1)) (z i) := by
  have hu : 0 < dt (side n) := by unfold dt side; positivity
  rw [← path_identity,← mul_assoc]
  exact square_product (fun i => weightAt S (z (i-1)) a (dt (side n)) i)
    (fun i => ticket e S δ (z (i-1)) (z i) a b (slack a b) (dt (side n)) i)
    (fun i => billAt e S δ (z (i-1)) (z i) a b (slack a b) (dt (side n)) i)
    (fun i => weightAt_nn S _ i ha.le hu.le)
    (fun i => ticket_ac e S δ _ _ i b _ ha hu)
    (fun i => ticket_bill e S δ _ _ i b ha hu (slack_gt ha hb).le (slack_le hb hc) hx)
    (fun i => billAt_nn e S δ _ _ i ha hb hu (slack_gt ha hb).le (slack_le hb hc) hx) f
    (mul_nonneg hv (test_pos S z a hg hk).le) hf

end AH.Census.Group
