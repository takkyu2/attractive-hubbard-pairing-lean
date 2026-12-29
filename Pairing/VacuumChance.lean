module

public import Pairing.LocalAtom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Probability available for insertion, with unmatched electrons retained -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {j : Y → X}
  (m : Move j) (hj : Function.Injective j) {C : Iso X Z} {S : Finset X}
  {A : Op X} {β r : ℝ}
local notation "L" => Tensor.left (Fock X) (Fock Z)

def chance (C : Iso X Z) (A : Op X) (β : ℝ) (i : Fock Y) :=
  ev A β (front C (m.inner (pin i)))

include hj
theorem chance_nn (ha : A.IsSymm) (C : Iso X Z) (β : ℝ) (i : Fock Y) :
    0 ≤ chance m C A β i := by
  let B := L (m.inner (pin i)) * C
  have h : front C (m.inner (pin i)) = Bᵀ*B := by
    change Cᵀ * L (m.inner (pin i)) * C = _
    unfold B
    rw [transpose_mul,Matrix.mul_assoc Cᵀ (L _)ᵀ,← Matrix.mul_assoc (L _)ᵀ,left_t,m.inner_t,
      ← map_mul,← m.inner_mul hj,pin_sq,Matrix.mul_assoc]
  rw [chance,h,Kraus.pair_sum,ev_sum]
  exact sum_nonneg fun _ _ => ev_square ha β _

omit hj in
theorem single_pin (hc : Passive S C) (A : Op X) (β : ℝ) (y : Y) :
    ev A β (mismatch (j y)) =
    ∑ i : Fock Y, (if i.1 y = i.2 y then (0:ℝ) else 1) * chance m C A β i := by
  have he : front C (m.inner (mismatch y)) = mismatch (j y) := by
    rw [m.inner_mismatch]
    change Cᵀ * L (mismatch _) * C = _
    rw [Matrix.mul_assoc,hc.singles,← Matrix.mul_assoc,hc.iso,Matrix.one_mul]
  have hs : mismatch y = ∑ i, mismatch y * pin i := by
    rw [← Finset.mul_sum,pins,Matrix.mul_one]
  rw [← he,hs]
  simp only [odd_pin,map_sum,map_smul,ev_sum,ev_smul,chance]

theorem available (hc : Passive S C) (h : Cleared j C) (ha : Rare A β r)
    (hr : (Fintype.card Y:ℝ)*r^2 ≤ 1/2) :
    1/2 ≤ chance m C A β (vac Y) := by
  have hs (y : Y) : ev A β (mismatch (j y)) ≤ r^2 := by
    have he := pow_le_pow_left₀ (rms_nonneg ..) (ha.small (j y)) 2
    rwa [rms_sq ha.sym,mismatch_t,mismatch_sq] at he
  have he := sum_le_sum (s := univ) fun y _ => hs y
  simp only [sum_const,card_univ,nsmul_eq_mul,single_pin m hc] at he
  rw [sum_comm] at he
  let P := chance m C A β
  have hi (i : Fock Y) :
      P i ≤ (if i = vac Y then P (vac Y) else 0) +
        ∑ y, (if i.1 y = i.2 y then (0:ℝ) else 1) * P i := by
    have hp : 0 ≤ P i := chance_nn m hj ha.sym C β i
    have hn (y : Y) : 0 ≤ (if i.1 y = i.2 y then (0:ℝ) else 1)*P i := by split <;> simp [hp]
    by_cases h₀ : i = vac Y
    · rw [ite_eq_left h₀,← h₀]
      exact le_add_of_nonneg_right (sum_nonneg fun y _ => hn y)
    rw [ite_eq_right h₀,zero_add]
    by_cases hd : i.1 = i.2
    · obtain ⟨y,hy⟩ : ∃ y, pin i * pair y y = pin i := by
        rcases dichotomy h₀ with ⟨y,hy⟩|he'
        · rw [odd_pin,hd,ite_eq_left rfl,zero_smul] at hy
          exact ⟨y,by rw [← hy,Matrix.zero_mul]⟩
        exact he'
      have hz : P i = 0 := by
        change ev A β (Cᵀ * L (m.inner (pin i)) * C) = 0
        rw [Matrix.mul_assoc,clear_pin m hj h hy,Matrix.mul_zero,ev,Matrix.mul_zero,trace_zero]
      exact hz.le.trans (sum_nonneg fun y _ => hn y)
    obtain ⟨y,hy⟩ : ∃ y, i.1 y ≠ i.2 y := by by_contra! k; exact hd (funext k)
    have hu := single_le_sum (fun y _ => hn y) (mem_univ y)
    rwa [ite_eq_right hy,one_mul] at hu
  have hu : ∑ i, P i = 1 := by
    unfold P chance
    rw [← ev_sum,← map_sum,← map_sum,pins,m.inner_one,front_unit hc,ev_one ha.sym]
  have ht := sum_le_sum (s := univ) fun i _ => hi i
  rw [hu,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at ht
  unfold P at ht
  linarith only [ht,he,hr]

end AH.Seed
