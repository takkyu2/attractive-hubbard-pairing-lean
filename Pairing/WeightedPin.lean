module

public import Pairing.PairChannel
public import Pairing.CutHamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Resistance bound for a smoothly localized particle number -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Tensor Copy Kraus Block Spectral Walk

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype I]
  {C : Iso X Y} {f : Y → X} {p q : X → ℝ} {A : Op X} {ε : I → Y}

def content (f : Y → X) (p : X → ℝ) :=
  ∑ y, (p (f y))^2 • pair (f y) (f y)
def expense (ε : I → Y) (f : Y → X) (p : X → ℝ) :=
  ∑ i, ∑ y, grad p (f y) (f (y+ε i))

theorem back_reference (hc : Divider f p q C) (ε : I → Y) (τ : ℝ) :
    back C (reference ε τ 1 τ) = τ • expense ε f p + content f p := by
  simp only [reference,double,num_eq,defects,map_add,map_smul,map_sum,hc.no_single,hc.double_inner,
    hc.gradient_inner,one_smul,sum_const_zero,smul_zero,add_zero,expense,content]
  rw [sum_comm]

omit [AddCommGroup Y] in
theorem front_count {D : Iso X X} (hd : Divider id q p D) (f : Y → X) :
    front D (count f) = content f p := by
  simp only [count,map_sum,hd.double_outer,content]

theorem front_cost {D : Iso X X} (hd : Divider id q p D) (ε : I → Y) (f : Y → X) :
    front D (cost ε f) = expense ε f p := by
  simp only [cost,map_sum,hd.gradient_outer,expense]

theorem front_sum {D : Iso X X} (A : Op X) (β : ℝ) (B : Op X) :
    ev A β (front D B) = ∑ k, state A β (part D k) B := by
  change ev A β (Dᵀ * left (Fock X) (Fock X) B * D) = _
  rw [left_sum,ev_sum]
  rfl

theorem weighted_pin {L w : ℕ} [NeZero w] (ha : A.IsSymm) (β : ℝ) (g : Grid ε L)
    (hf : Function.Injective f) (h : ∀ x, (p x)^2 + (q x)^2 = 1) (hw : w ≤ L) :
    ev A β (content f p) ≤ Fintype.card Y / (w:ℝ)^Fintype.card I +
      resistance I (2*w) * (2*(w:ℝ))^Fintype.card I * ev A β (expense ε f p) := by
  obtain ⟨D,hd⟩ := divide (q := p) (p := q) (Function.injective_id (α := X))
    (fun x => (add_comm ..).trans (h x)) (by simp)
  have hh := sum_le_sum (s := univ) fun k _ => block_pin g ha β (part D k) hf hw
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← front_sum,← front_sum,← front_sum,front_unit hd.toPassive,ev_one ha,
    front_cost hd,front_count hd,mul_one] at hh
  exact hh

theorem expense_nn (ha : A.IsSymm) (β : ℝ) (ε : I → Y) (f : Y → X) (p : X → ℝ) :
    0 ≤ ev A β (expense ε f p) := by
  simp only [expense,ev_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_square ha β _

end AH.Split
