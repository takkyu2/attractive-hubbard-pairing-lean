module

public import Pairing.DetourCut
public import Pairing.TieSector
import Mathlib.Tactic.Ring

/-! # Choosing a unit integral flow from two-sided cut connectivity -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

def swing (u v : E → V) : Potential.Graph V (E × Bool) where
  src j := if j.2 then v j.1 else u j.1
  dst j := if j.2 then u j.1 else v j.1

def Joins (u v : E → V) (S : Finset E) (a b : V) :=
  ∀ f : V → ℝ, (∀ e ∈ S, f (u e) = f (v e)) → f a = f b

def walkOn (S : Finset E) (j : E × Bool) := j.1 ∈ S

omit [Fintype E] in
theorem Joins.trail (h : Joins u v S a b) :
    ∃ J, (swing u v).Trail (walkOn S) b a J := by
  let g := swing u v
  let f := fun x => g.reaches (walkOn S) x b
  have he : bit (f a) = bit (f b) := h (fun x => bit (f x)) (by
    intro e he
    apply congrArg bit
    apply propext
    constructor
    · intro hu
      have hw : g.reaches (walkOn S) (g.dst (e,true)) b := hu
      exact hw.more (a := (e,true)) he
    intro hv
    have hw : g.reaches (walkOn S) (g.dst (e,false)) b := hv
    exact hw.more (a := (e,false)) he)
  have hb : f b := Potential.Graph.reaches.refl _
  by_contra hn
  rw [bit_true hb,bit_false (show ¬ f a from hn)] at he
  exact zero_ne_one he

def current (J : Finset (E × Bool)) (e : E) : ℤ :=
  (if (e,false) ∈ J then 1 else 0) - (if (e,true) ∈ J then 1 else 0)

omit [Fintype E] in
theorem unit (J : Finset (E × Bool)) (e : E) : |current J e| ≤ 1 := by
  unfold current
  split_ifs <;> norm_num

omit [Fintype E] in
theorem allowed {H : Potential.Graph V E} {Q : E → Prop} (h : H.Trail Q b a S) :
    ∀ j ∈ S, Q j := by
  induction h with
  | nil => simp
  | cons ha _ _ _ ih =>
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ha
    exact ih _ hj

omit [Fintype E] in
theorem uses {J : Finset (E × Bool)} (h : (swing u v).Trail (walkOn S) b a J)
    (hj : current J e ≠ 0) : e ∈ S := by
  have hs := allowed h
  by_contra hn
  exact hj (by simp [current,show (e,false) ∉ J from fun h => hn (hs _ h),
    show (e,true) ∉ J from fun h => hn (hs _ h)])

theorem div_current {J : Finset (E × Bool)} (h : (swing u v).Trail (walkOn S) b a J) :
    Tie.div u v (current J) = Tie.point a - Tie.point b := by
  ext z
  have he := h.real (fun x => Tie.point x z)
  rw [show J = univ.filter (· ∈ J) by simp] at he
  rw [sum_filter,Fintype.sum_prod_type] at he
  rw [Tie.div,Finset.sum_apply,Pi.sub_apply,← he]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,swing,current,Bool.false_eq_true,
    ite_true,ite_false]
  split_ifs <;> push_cast <;> ring

end AH.Route
