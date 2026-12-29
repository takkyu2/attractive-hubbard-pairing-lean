module

public import Pairing.ClockBackground
public import Pairing.SignedStep
public import Pairing.FractionPins
public import Pairing.Sampled
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Cost of forcing an arbitrary set of stages to have a mark -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep.Beacon
open GibbsTrace Wire Records

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n : ℕ}
local notation "ν₀" => probMass δ t U μ β i
local notation "C₀" => combined δ t U μ β i (dt (side n))
def demand (S : Finset (Fin (side n))) (s : Coord n) (q : Mark X) :=
  if (zIndex n).symm s ∈ S ∧ q = none then 0 else C₀ q

theorem compressed (S : Finset (Fin (side n)))
    (hm : ∀ T : Record X (side n), 0 ≤ mass U β T) :
    (∑ T ∈ univ.filter (fun T : Record X (side n) => S ⊆ occupiedSteps T), ν₀ T) =
    (cycleProd (fun k => ∑ a, demand δ t U μ β i S k a)).trace := by
  rw [Many.marginals,← Equiv.sum_comp ((zIndex n).arrowCongr (Equiv.refl (Mark X)))
    (fun T => (cycleProd (fun k => demand δ t U μ β i S k (T k))).trace),sum_filter]
  refine sum_congr rfl fun T _ => ?_
  split
  · rename_i h
    rw [probMass,abs_of_nonneg (hm T),← grid_value,← Census.combined_trace]
    have he (k : Coord n) : ¬((zIndex n).symm k ∈ S ∧ T ((zIndex n).symm k) = none) :=
      fun hn => (mem_filter.mp (h hn.1)).2 hn.2
    simp only [demand,Equiv.arrowCongr_apply,Equiv.refl_apply,ite_eq_right (he _),cycleProd,
      Function.comp_def,Equiv.symm_apply_apply,atWord]
  rename_i h
  obtain ⟨k,hk,hk'⟩ := not_subset.mp h
  have hs : T k = none := by simpa [occupiedSteps] using hk'
  rw [cycle_trace]
  symm
  exact sum_eq_zero fun s _ => prod_eq_zero (mem_univ (zIndex n k))
    (by simp [demand,hk,hs])

omit [AddCommGroup X] [Fintype I] in
theorem seal_cap (p : X × Bool) : Bound (Census.sealAt p) 1 := by
  have he : ∀ x y, |Census.sealAt p x y| ≤ if x = y then 1 else 0 := by
    intro x y
    have hh : Census.sealAt p x y =
        if x = y ∧ Census.accepts (Census.restrict (Function.Embedding.refl X) x) p
        then 1 else 0 := Census.seal_entry (Function.Embedding.refl X) p x y
    rw [hh]
    split
    · rename_i h
      simp [h.1]
    split <;> norm_num
  constructor
  · intro x; exact (sum_le_sum fun y _ => he x y).trans (by simp)
  intro x; exact (sum_le_sum fun y _ => he y x).trans (by simp)

def forceCost (X : Type) [Fintype X] (U β : ℝ) (N : ℕ) :=
  2 * (dt N * (β*U/2) * (Fintype.card (X × Bool):ℝ))

variable {U β}

theorem forced (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ n m, N = side n → side n = m+m → ∀ S : Finset (Fin (side n)),
      (∑ T ∈ univ.filter (fun T : Record X (side n) => S ⊆ occupiedSteps T), ν₀ T) ≤
        2 * Z δ t U μ β * forceCost X U β N ^ S.card := by
  have hz := Z_pos δ t U μ β
  filter_upwards [back_price δ t U μ β i,
    Census.rare (Fock X) (show 0 < 2*Z δ t U μ β by positivity)
      (show (1:ℝ) < 2 by norm_num),mass_nonneg X hU.le hβ.le] with N hb hr hm n m hN h S
  subst N
  rw [compressed δ t U μ β i S hm]
  let a := forceCost X U β (side n)
  let p := fun k : Coord n => if (zIndex n).symm k ∈ S then a else 1
  have hs : ∏ k, p k = a ^ S.card := by
    rw [← Equiv.prod_comp (zIndex n)]
    simp only [p,Equiv.symm_apply_apply,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  have ha : 0 ≤ a := by unfold a forceCost dt; positivity
  rw [← hs]
  refine (le_abs_self _).trans (priced_cycle h (by unfold side at h; omega)
    (fun k => by unfold p; split <;> positivity) ?_)
  intro k
  by_cases hk : (zIndex n).symm k ∈ S
  · simp only [p,ite_eq_left hk,demand,hk,true_and,Fintype.sum_option,ite_true,
      reduceCtorEq,ite_false,zero_add]
    apply hr m _ _ h (by unfold dt; positivity)
    have hb' := Bound.sum (d := univ) (fun q : X × Bool => fun _ =>
      (seal_cap q).smul (show 0 ≤ dt (side n)*(β*U/2) by unfold dt; positivity))
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,mul_comm (Fintype.card (X × Bool):ℝ)] at hb'
    exact hb'
  simp only [p,ite_eq_right hk,demand,hk,false_and,ite_false]
  exact hb m h

end AH.Sweep.Beacon
