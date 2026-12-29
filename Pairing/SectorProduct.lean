module

public import Pairing.SectorClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Joint reference law relative to independent regions -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] [Fintype C] (F : J → C) {x : ℝ} {n : ℕ}

def ratioRate (x : ℝ) :=
  (∏ c, (1 + x*(sites F c).card)) / (1+x*Fintype.card J)

theorem sum_sites : (∑ c, ((sites F c).card:ℝ)) = Fintype.card J := by
  have he : ∀ j ∈ (univ : Finset J), F j ∈ univ := fun j _ => mem_univ _
  simpa [sites] using sum_fiberwise_of_maps_to he (fun _ => (1:ℝ))

theorem ratio_le (hx : 0 ≤ x) : ratioRate F x ≤ Real.exp ((x*Fintype.card J)^2) := by
  rw [ratioRate,div_le_iff₀ (by positivity)]
  apply le_trans _ (Renewal.exp_ratio (by positivity : 0 ≤ x * Fintype.card J))
  rw [← sum_sites F,Finset.mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun c _ => by positivity)
    (fun c _ => by rw [add_comm]; exact Real.add_one_le_exp _)

def rate (S : Finset (Coord n)) (x : ℝ) (i : Coord n) := if i ∈ S then x else 0

theorem rate_nn (S : Finset (Coord n)) (hx : 0 ≤ x) (i : Coord n) : 0 ≤ rate S x i := by
  unfold rate; positivity

theorem divide (S : Finset (Coord n)) (w : Fock J) (a u : ℝ) (i : Coord n) (p : Mark J)
    (hx : 0 ≤ u*a) :
    weightAt S w a u i p = ratioRate F (rate S (u*a) i) *
      ∏ c, unit F c w (rate S (u*a) i) (selectMark F c p) := by
  let y := rate S (u*a) i
  have hy := rate_nn S hx i
  have h₀ : (∏ c, (1+y*(sites F c).card)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => by dsimp only [y]; positivity)
  simp only [ratioRate,unit,prod_div_distrib]
  change _ = ((∏ c, (1+y*(sites F c).card)) / _) * (_ / (∏ c, (1+y*(sites F c).card)))
  rw [div_mul_div_comm,mul_comm _ (∏ c, piece F c w _ (selectMark F c p)),mul_div_mul_right _ _ h₀]
  cases p with
  | none => by_cases hi : i ∈ S <;> simp [weightAt,hi,rate,tick,selectMark,piece]
  | some p =>
    rw [prod_eq_single (F p.1)]
    · by_cases hi : i ∈ S <;> by_cases h : w.1 p.1 = p.2 <;>
        simp [weightAt,hi,rate,tick,selectMark,piece,h]
    · intro c _ hc
      simp [selectMark,Ne.symm hc,piece]
    simp

theorem bounded_ratio {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ S : Finset (Coord n), N = side n →
      (∏ i, ratioRate F (rate S (dt N * a) i)) ≤ 2 := by
  have he := (Wire.dt_zero.mul_const ((a*Fintype.card J)^2)).rexp
  rw [zero_mul,Real.exp_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop (0:ℕ)]
    with N hN hn n S hh
  have hx : 0 ≤ dt N*a := by unfold dt; positivity
  have h (i) : 0 ≤ ratioRate F (rate S (dt N*a) i) := by
    have hr := rate_nn S hx i
    exact div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
  have h' (i) : ratioRate F (rate S (dt N*a) i) ≤ Real.exp ((dt N*a*Fintype.card J)^2) := by
    apply (ratio_le _ (rate_nn S hx i)).trans
    rw [Real.exp_le_exp,rate]
    split
    · exact le_rfl
    simp [sq_nonneg]
  apply (prod_le_prod₀ (s := univ) (fun i _ => h i) (fun i _ => h' i)).trans
  rw [prod_const,card_univ,show Fintype.card (Coord n) = N by simp [Coord,hh],← Real.exp_nat_mul]
  exact le_trans (le_of_eq (congrArg Real.exp (by unfold dt; field_simp))) hN

end AH.Census.Group
