module

public import Pairing.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local version of the electronic square bound, with explicit boundary error -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace
variable {X Y : Type} [Fintype X] [Fintype Y] {B : Op X} {t U ν β : ℝ}

theorem site_nn (ha : B.IsSymm) (β : ℝ) (x : X) : 0 ≤ ev B β (siteN x) := by
  rw [siteN,ev_add]
  exact add_nonneg (ev_square ha β _) (ev_square ha β _)

theorem site_cap (ha : B.IsSymm) (β : ℝ) (x : X) : ev B β (siteN x) ≤ 2 := by
  rw [siteN,ev_add]
  have h (s : Bool) : ev B β (num s x) ≤ 1 :=
    ev_bound ha (hop_bound s x x) β
  linarith only [h false,h true]

theorem number_nn (ha : B.IsSymm) (β : ℝ) (f : Y → X) : 0 ≤ ev B β (number f) := by
  rw [number,ev_sum]
  exact sum_nonneg fun _ _ => site_nn ha β _

theorem count_nn (ha : B.IsSymm) (β : ℝ) (f : Y → X) : 0 ≤ ev B β (count f) := by
  rw [count,ev_sum]
  exact sum_nonneg fun _ _ => ev_square ha β _

theorem singles_nn (ha : B.IsSymm) (β : ℝ) (f : Y → X) : 0 ≤ ev B β (singles f) := by
  rw [singles,ev_sum]
  exact sum_nonneg fun y _ => by
    simpa only [mismatch_t,mismatch_sq] using ev_square ha β (mismatch (f y))

variable [AddCommGroup Y] {ε : Bool → Y} {f : Y → X}

theorem cost_nn (ha : B.IsSymm) (β : ℝ) (ε : Bool → Y) (f : Y → X) :
    0 ≤ ev B β (cost ε f) := by
  simp only [cost,ev_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_square ha β _

theorem number_total (B : Op X) (β : ℝ) (ε : Bool → Y) (f : Y → X) :
    (∑ y, ∑ j : Dir Bool, (ev B β (siteN (f y)) + ev B β (siteN (f (near ε y j))))) =
      8 * ev B β (number f) := by
  have en := sum_near_rev ε (fun x _ => ev B β (siteN (f x)))
  simp only [sum_add_distrib, en,sum_const,card_univ,nsmul_eq_mul,dir_card,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum,number,ev_sum]
  ring

theorem cost_total (B : Op X) (β : ℝ) (ε : Bool → Y) (f : Y → X) :
    (∑ y, ∑ j, ev B β (pairGrad (f y) (f (near ε y j)))) = 2 * ev B β (cost ε f) := by
  rw [sum_near_twice ε (fun x y => ev B β (pairGrad (f x) (f y)))
    (fun x y => by rw [pairGrad_symm]),cost,ev_sum,two_mul]
  simp only [ev_sum]
  rw [sum_comm]

variable [AddCommGroup X] {δ : Bool → X} {η : Y → Dir Bool → ℝ}
  (hs : Simple δ) (b : Fit δ ε f η)
include hs b

theorem block_diagonal (ha : B.IsSymm) (β : ℝ) :
    (∑ y, ∑ j, ev B β (spokes δ (f y) j * spokes δ (f y) j)) + 4 * ev B β (cost ε f) ≤
    16 * ev B β (number f) + 24 * surface η := by
  have e (y : Y) (j : Dir Bool) : ev B β (spokes δ (f y) j * spokes δ (f y) j) +
      2 * ev B β (pairGrad (f y) (f (near ε y j))) ≤
      2 * (ev B β (siteN (f y)) + ev B β (siteN (f (near ε y j)))) + 24 * η y j := by
    rcases lt_or_ge (η y j) 1 with h|h
    · have he := link_energy ha β (hs.distinct δ (f y) j).symm
      rw [pairEnergy,ev_add,ev_add,b.interior y j h] at he
      rw [spokes,b.interior y j h]
      linarith only [he,b.nn y j,count_nonneg ha β (f y) (f (near ε y j))]
    have he := ev_square_bound ha (link_bound (f y) (near δ (f y) j)) (by norm_num) β
    rw [link_t] at he
    unfold spokes
    linarith only [he,h,grad_cap ha β (f y) (f (near ε y j)),
      site_nn ha β (f y),site_nn ha β (f (near ε y j))]
  have he := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun j _ => e y j
  simp only [sum_add_distrib,← Finset.mul_sum,cost_total] at he
  have hn := number_total B β ε f
  rw [show surface η = ∑ y, ∑ j, η y j from rfl]
  simp only [sum_add_distrib] at hn
  linarith only [he,hn]

variable {w : Arc X Bool → ℝ}
local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "J" => scale t U
local notation "V" => (Fintype.card Y:ℝ)
variable (h : Region t U ν β) (hw : Flat ν w)
include h hw

theorem block_fan :
    (∑ y, ev A β (fan δ (f y) * fan δ (f y))) + 4 * ev A β (cost ε f) ≤
    16 * ev A β (number f) + 24 * surface η + 512*ν^2*V := by
  have e := sum_le_sum (s := univ) fun y _ => weak_fan δ h hw hs (f y)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at e
  linarith only [e,block_diagonal hs b (electric_symm δ t U m hw.even) β]

theorem block_lower :
    J * (ev A β (cost ε f) - ν/2 * ev A β (number f) -
      (4128*ν^2*V + 2006*surface η)) ≤
    U/2 * ev A β (singles f) - t * ev A β (removed δ w f) +
      (4*d-ν)*J/2 * ev A β (number f) := by
  have ha := electric_symm δ t U m hw.even
  have e := sum_le_sum (s := univ) fun y _ => complete_square δ ha β t h.hU (f y)
  have ec := cut_bound h hw hs b
  simp only [transfer_odd ha β t hs,← Finset.mul_sum] at ec
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at e
  have hf := mul_le_mul_of_nonneg_left (block_fan hs b h hw) (Jpos h).le
  rw [singles,ev_sum]
  have hd : (d:ℝ) = 2 := by norm_num
  rw [hd]
  linarith only [e,ec,hf]

end AH.Block
