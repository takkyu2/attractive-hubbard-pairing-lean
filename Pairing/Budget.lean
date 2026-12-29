module

public import Pairing.Square
public import Pairing.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A first energy budget and bounds for translated pair differences -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) (t U μ β : ℝ)

def gradientCost (i : I) := avg δ t U μ β (pairGrad 0 (δ i))
def perSite := ev (H δ t U μ) β (pairK δ) / (Fintype.card X : ℝ)

theorem gradientCost_nonneg (i : I) : 0 ≤ gradientCost δ t U μ β i :=
  avg_square δ t U μ β _

theorem gradientCost_eq (x : X) (i : I) :
    avg δ t U μ β (pairGrad x (x+δ i)) = gradientCost δ t U μ β i := by
  obtain ⟨p,hp⟩ := orth_shift x
  have e := p.invariant δ t U μ β (translate_H hp δ t U μ) (pairGrad 0 (δ i))
  simp only [pairGrad,map_mul,p.transp,map_sub,translate_b hp,add_zero] at e
  exact e

theorem pairGrad_le (x y : X) :
    avg δ t U μ β (pairGrad x y) ≤ avg δ t U μ β (pairEnergy x y) := by
  rw [pairEnergy,avg_add,avg_add,avg_ev δ t U μ β (countBoth x y)]
  have h := count_nonneg (H_symm δ t U μ) β x y
  exact le_add_of_nonneg_right (add_nonneg h h)

theorem gradient_le : ∑ i, gradientCost δ t U μ β i ≤ perSite δ t U μ β := by
  have hv : 0 < (Fintype.card X:ℝ) := by positivity
  have e := sum_le_sum (s := univ) fun (x : X) _ => sum_le_sum (s := univ) fun (i : I) _ =>
     (gradientCost_eq δ t U μ β x i).symm.le.trans (pairGrad_le δ t U μ β x (x+δ i))
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  rw [perSite,le_div_iff₀ hv,mul_comm,pairK]
  simpa only [ev_sum,avg_ev] using e

theorem perSite_nonneg : 0 ≤ perSite δ t U μ β :=
  (sum_nonneg fun i _ => gradientCost_nonneg δ t U μ β i).trans (gradient_le ..)

theorem gradient_one (i : I) : gradientCost δ t U μ β i ≤ perSite δ t U μ β :=
  (single_le_sum (f := gradientCost δ t U μ β)
    (fun j _ => gradientCost_nonneg δ t U μ β j) (mem_univ i)).trans (gradient_le ..)

theorem rms_step (x : X) (i : I) :
    rms (H δ t U μ) β (b x - b (x+δ i)) ≤ Real.sqrt (perSite δ t U μ β) := by
  apply Real.sqrt_le_sqrt
  rw [← avg_ev,← pairGrad,gradientCost_eq]
  exact gradient_one ..

variable {t U β} {ν : ℝ}
local notation "d" => Fintype.card I
local notation "m" => chem d t U ν

theorem budget (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β) :
    perSite δ t U m β ≤
      (ν/2 + loss d t U/4) * density δ t U m β + Real.log 4 / (β * scale t U) := by
  have hv : 0 < (Fintype.card X:ℝ) := by positivity
  have hb := h.hβ
  have hj := h.Jpos
  have e := (electronic_lower δ hs h).trans (internal_energy δ t U m hb)
  rw [perSite,density,avg_ev]
  field_simp at e ⊢
  linarith only [e]

end AH
