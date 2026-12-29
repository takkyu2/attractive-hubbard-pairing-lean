module

public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From exponential physical radii to planar dyadic witness requests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Risk QXY

variable {β : ℕ} {D : Ω → Spot (Site n) → Prop} {A : Ω → Finset (Site n)}
  {Q : List (Request n)} {x y : Request n}

theorem spacing (h : distant x y) : separate dist x y :=
  (Nat.add_le_add (Nat.lt_two_pow_self (n := x.1)) (Nat.lt_two_pow_self (n := y.1))).trans_lt h

theorem list_zip (hq : Q.Pairwise distant) :
    pack dist Q.toFinset ∧ fee ((2:ℝ)^β)⁻¹ Q.toFinset = priceOf (tax β) Q := by
  induction Q with
  | nil => simp [pack,fee]
  | cons x Q ih =>
    obtain ⟨hx,hq⟩ := List.pairwise_cons.mp hq
    obtain ⟨hd,hf⟩ := ih hq
    rw [List.toFinset_cons]
    constructor
    · intro y hy z hz he
      rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
      · exact False.elim (he rfl)
      · exact spacing (hx _ (List.mem_toFinset.mp hz'))
      · exact spacing (hx _ (List.mem_toFinset.mp hy')).symm
      exact hd _ hy' _ hz' he
    have hn : x ∉ Q.toFinset := by
      intro h
      have hh := hx x (List.mem_toFinset.mp h)
      simp [distant] at hh
    rw [fee,prod_insert hn,price_cons,← hf,fee,rad,tax,inv_pow,pow_mul]

theorem for_list (D : Ω → Spot (Site n) → Prop) (Q : List (Request n)) (o : Ω) :
    event D Q o = seen D Q.toFinset o := by
  induction Q with
  | nil => simp [seen,bit]
  | cons x Q ih =>
    simp only [event_cons,ih,seen,List.toFinset_cons,forall_mem_insert,bit_and]

theorem Rare.thin (h : Rare μ dist A ((2:ℝ)^β)⁻¹) : Thin μ β A := by
  obtain ⟨D,k,hc,hj⟩ := h
  refine ⟨D,k,⟨hc.bound,hc.covers⟩,fun Q hq => ?_⟩
  rw [← (list_zip (β := β) hq).2,show event D Q = seen D Q.toFinset from funext (for_list D Q)]
  exact hj _ (list_zip (β := β) hq).1

end AH.Veil
