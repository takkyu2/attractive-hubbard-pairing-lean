module

public import Pairing.ProjectedStep
public import Pairing.Sealed
public import Pairing.WirePrice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Reorganizing edge costs slice by slice -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
variable {n : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W]
  (r : Pins n X W) (F : Finset (Edge n X I W)) (a b : ℝ)

def toll (k : Coord n) :=
  verticalPrice a (marked F k) * (if forced F k then 4*b else 1) *
    (if k = r.first then 4 else 1) * (if k = r.last then 4 else 1)

omit [Fintype W] [Fintype I] in
theorem toll_nn (hb : 0 ≤ b) (k : Coord n) : 0 ≤ toll r F a b k := by
  unfold toll verticalPrice
  split_ifs <;> positivity

omit [Fintype W] [Fintype I] in
theorem time_prod (k : Coord n) :
    (∏ x : X, ∏ s : Bool, if vert (k,x) s ∈ F then Real.exp (-a) else 1) =
      verticalPrice a (marked F k) := by
  rw [verticalPrice,mul_comm,Real.exp_nat_mul,← Finset.prod_const,marked,prod_filter,
    Fintype.prod_prod_type]

variable {F} {ω : History n X I} (hw : F ⊆ sel ω)
include hw

theorem unique_move (k : Coord n) (x : X) (j : Move I) (hx : sideway (k,x) j ∈ F)
    {y : X} {l : Move I} (hy : sideway (k,y) l ∈ F) : (y,l) = (x,j) := by
  exact Option.some.inj (((sel_side ω k y l (W := W)).mp (hw hy)).symm.trans
    ((sel_side ω k x j (W := W)).mp (hw hx)))

theorem space_prod (k : Coord n) :
    (∏ x : X, ∏ j : Move I, if sideway (k,x) j ∈ F then 4*b else 1) =
      if forced F k then 4*b else 1 := by
  split
  · rename_i he
    obtain ⟨x,j,hx⟩ := he
    rw [prod_eq_single_of_mem x (mem_univ _)]
    · rw [prod_eq_single_of_mem j (mem_univ _),ite_eq_left hx]
      exact fun l _ hl => ite_eq_right (fun hy => hl (congrArg Prod.snd (unique_move hw k x j hx hy)))
    intro y _ hy
    exact prod_eq_one fun l _ => ite_eq_right fun hl => hy (congrArg Prod.fst (unique_move hw k x j hx hl))
  rename_i he
  exact prod_eq_one fun x _ => prod_eq_one fun j _ => ite_eq_right fun h => he ⟨x,j,h⟩

theorem toll_prod : ∏ k, toll r F a b k = 16 * ∏ i ∈ F, cost a b i := by
  have hp : ∏ i ∈ F, cost a b i = ∏ i, if i ∈ F then cost a b i else 1 := by
    rw [prod_ite_mem,univ_inter]
  rw [hp,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [toll,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,
    Fintype.prod_prod_type,cost,ite_self,prod_const_one,mul_one]
  have hs := space_prod b hw
  simp only [Fintype.prod_prod_type] at hs
  simp_rw [time_prod,hs]
  ring

end AH.Wire
