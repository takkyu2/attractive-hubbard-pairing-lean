module

public import Pairing.ClockRoom
public import Pairing.RenewalTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The two-site renewal law in an arbitrary regional trial -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C : Type} (b : Bin n) (R : Tape n J) (j k : J)

def checkPair (q : Mark J) : Bool := decide (present j q ∨ present k q)

def Bin.emb : Fin b.len ↪ Coord n where
  toFun i := b.slot i.val
  inj' := fun _ _ he => Fin.ext (b.injective (Fin.isLt _) (Fin.isLt _) he)

def hits : Renewal.Bits b.len := fun i => checkPair j k (R (b.emb i))

variable {F : J → C} {c : C} {j k} (hj : F j = c) (hk : F k = c)
include hj hk

theorem hits_local : hits b (recordOf F R c) j k = hits b R j k := by
  funext i
  simp only [hits,checkPair,present_iff,recordOf,select_spec F c hj,select_spec F c hk]

variable [Fintype J] {x : ℝ} (hx : 0 < x) (hne : j ≠ k)
include hne

theorem dim_lower : 2 ≤ ((sites F c).card:ℝ) := by
  have hs : ({j,k} : Finset J) ⊆ sites F c := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_filter.mpr ⟨mem_univ _,hj⟩
    obtain rfl := mem_singleton.mp hi
    exact mem_filter.mpr ⟨mem_univ _,hk⟩
  have := card_le_card hs
  rw [card_pair hne] at this
  exact_mod_cast this

def corrected (m x : ℝ) := x/(1+x*(m-2))

include hx

theorem hit_union (w : Fock J) :
    chance (unit F c w x) (fun q => checkPair j k q = true) =
      Renewal.hit (corrected (sites F c).card x) := by
  have he : chance (unit F c w x) (fun q => checkPair j k q = true) =
      chance (unit F c w x) (present j) + chance (unit F c w x) (present k) := by
    rw [chance,chance,chance,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    have hn : present j q → ¬present k q :=
      fun h h' => hne (Option.some.inj (h.symm.trans h'))
    by_cases hi : present j q
    · simp [checkPair,hi,hn hi]
    simp [checkPair,hi]
  rw [he,present_chance w x hj,present_chance w x hk,Renewal.hit,corrected]
  have hn := sub_nonneg.mpr (dim_lower hj hk hne)
  field_simp
  ring

theorem unit_law (w : Fock J) (v : Bool) :
    ∑ q, (if checkPair j k q = v then unit F c w x q else 0) =
      Renewal.trial (Renewal.hit (corrected (sites F c).card x)) v := by
  cases v
  · simp only [Renewal.trial,Bool.false_eq_true,ite_false,← hit_union hj hk hx hne w]
    rw [eq_sub_iff_add_eq,chance,← sum_add_distrib,← unit_one F c w hx.le]
    exact sum_congr rfl fun q _ => by cases checkPair j k q <;> simp
  rw [Renewal.trial,ite_eq_left rfl,← hit_union hj hk hx hne w,chance]
  exact sum_congr rfl fun q _ => by split_ifs <;> rfl

theorem union_law (z : State J n) {S : Finset (Coord n)} (hs : b.indices ⊆ S)
    (f : Renewal.Bits b.len → ℝ) :
    ∑ R, f (hits b R j k)*trialLaw F c S z x R =
      Renewal.E (Renewal.hit (corrected (sites F c).card x)) f := by
  have hh := restricted b.emb (fun i => unit F c (z (i-1)) (rate S x i))
    (checkPair j k) (Renewal.trial (Renewal.hit (corrected (sites F c).card x)))
    (fun i => unit_one F c _ (rate_nn S hx.le i))
    (fun l v => by
      rw [rate,ite_eq_left (hs (b.slot_mem l.isLt) : b.emb l ∈ S)]
      exact unit_law hj hk hx hne _ v) f
  unfold hits trialLaw
  rw [hh]
  exact sum_congr rfl fun _ _ => mul_comm ..

end AH.Census.Group
