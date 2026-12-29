module

public import Pairing.WeakField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging a hopping term exactly once, including crossing bonds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace

variable {X Y : Type} [Fintype X] [Fintype Y] {t U ν β : ℝ}

def transferEV (A : Op X) (β t : ℝ) (x y : X) :=
  t * (ev A β (hop false x y) + ev A β (hop true x y))

def activityEV (A : Op X) (β t : ℝ) (x y : X) :=
  t * (|ev A β (hop false x y)| + |ev A β (hop true x y)|)

theorem transfer_le (A : Op X) (β : ℝ) (ht : 0 < t) (x y : X) :
    |transferEV A β t x y| ≤ activityEV A β t x y := by
  rw [transferEV,activityEV,abs_mul,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) ht.le

variable [AddCommGroup X] {δ : Bool → X} {w : Arc X Bool → ℝ} {f : Y → X}
local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "J" => scale t U

theorem sum_in (δ : Bool → X) (hf : Function.Injective f) (p : X → X → ℝ) :
    (∑ a, if dst δ a ∈ Set.range f then p (dst δ a) (src δ a) else 0) =
      ∑ y, ∑ j, p (f y) (near δ (f y) j) := by
  rw [← sum_near δ (fun x z => if x ∈ Set.range f then p x z else 0),
    ← range_sum hf (fun x => ∑ j, p x (near δ x j))]
  exact sum_congr rfl fun x _ => by split <;> simp [*]

variable (δ) in
theorem weak_activity (h : Region t U ν β) (hw : Flat ν w)
    {x y : X} (e : x ≠ y) : activityEV A β t x y ≤ 1000*J := by
  rw [activityEV,mul_add]
  linarith only [weak_hop δ h hw e false,weak_hop δ h hw e true]

variable [AddCommGroup Y] {ε : Bool → Y} {η : Y → Dir Bool → ℝ}
  (h : Region t U ν β) (hw : Flat ν w) (hs : Simple δ) (b : Fit δ ε f η)

def surface (η : Y → Dir Bool → ℝ) := ∑ y, ∑ j, η y j

include b in
theorem crossing (r : ℝ) (hr : 0 ≤ r) :
    (∑ a, if src δ a ∈ Set.range f then
        (if dst δ a ∈ Set.range f then 0 else r) else 0) ≤ r * surface η := by
  rw [← sum_rev]
  simp only [dst_rev,src_rev]
  rw [sum_in δ b.inj (fun _ x => if x ∈ Set.range f then 0 else r),
    surface,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg hr (b.nn y j)
  rename_i hn
  refine le_mul_of_one_le_right hr (le_of_not_gt fun he => hn ?_)
  exact ⟨_,(b.interior y j he).symm⟩

include h hw hs b in
theorem cut_bound :
    t * ev A β (removed δ w f) ≤
      (∑ y, ∑ j, transferEV A β t (f y) (near δ (f y) j)) +
      4000*J*ν^2*Fintype.card Y + 2000*J*surface η := by
  let val (x z : X) := transferEV A β t x z + 1000*J*ν^2
  have hj := Jpos h
  have hh (a : Arc X Bool) : t * ev A β
      (if dst δ a ∈ Set.range f ∨ src δ a ∈ Set.range f then w a • bond δ a else 0) ≤
      (if dst δ a ∈ Set.range f then val (dst δ a) (src δ a) else 0) +
      (if src δ a ∈ Set.range f then
        (if dst δ a ∈ Set.range f then 0 else 2000*J) else 0) := by
    let R := transferEV A β t (dst δ a) (src δ a)
    have hr : |R| ≤ 1000*J := (transfer_le A β h.ht ..).trans
      (weak_activity δ h hw (edge_distinct δ hs.nz a))
    have e : t * ev A β (w a • bond δ a) = w a * R := by
      rw [ev_smul,bond,ev_add]
      unfold R transferEV; ring
    by_cases hx : dst δ a ∈ Set.range f
    · rw [ite_eq_left (Or.inl hx),e,ite_eq_left hx,ite_eq_left hx,ite_self,add_zero]
      have he := mul_le_mul (hw.close a) hr (abs_nonneg _) (sq_nonneg _)
      rw [← abs_mul] at he
      change w a * R ≤ R + _
      linarith only [(le_abs_self _).trans he]
    by_cases hy : src δ a ∈ Set.range f
    · rw [ite_eq_left (Or.inr hy),e,ite_eq_right hx,ite_eq_left hy,ite_eq_right hx,zero_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      linarith only [mul_le_mul (hw.le h a) hr (abs_nonneg _) (by norm_num)]
    rw [ite_eq_right (not_or.mpr ⟨hx,hy⟩),ite_eq_right hx,ite_eq_right hy]
    simp [ev]
  rw [removed,ev_sum,Finset.mul_sum]
  apply (sum_le_sum fun a _ => hh a).trans
  rw [sum_add_distrib,sum_in δ b.inj val]
  refine add_le_add ?_ (crossing b _ (by positivity))
  simp only [val,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,dir_card,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem transfer_odd {B : Op X} (ha : B.IsSymm) (β t : ℝ) (hs : Simple δ) (x : X) :
    (∑ j, transferEV B β t x (near δ x j)) = t * ev B β (mismatch x * fan δ x) := by
  have h := congrArg (ev B β) (fan_odd δ hs x)
  rw [ev_add, ← ev_t ha β (fan δ x * mismatch x),transpose_mul,mismatch_t,fan_t,← two_mul] at h
  have e (s : Bool) (y : X) : ev B β (hop s y x) = ev B β (hop s x y) := by
    rw [← hop_t,ev_t ha]
  conv_rhs at h => simp only [fan,spokes,link,jump,ev_sum,ev_add,e,sum_add_distrib]
  simp only [transferEV,← Finset.mul_sum,sum_add_distrib]
  congr 1
  linarith only [h]

end AH.Block
