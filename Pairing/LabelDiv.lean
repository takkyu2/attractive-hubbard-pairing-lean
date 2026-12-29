module

public import Pairing.LabelSticky
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The effect of choosing the other end of every edge on the augmented cell profile -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

def target (Y : Type) {E C : Type} (u : E → C) (e : E) : Y ⊕ C := .inr (u e)

def group (a : I → Tag Y E C) (i : I) := edge (a i)

def volume (a : I → Tag Y E C) := N (group a)
def flow (a : I → Tag Y E C) (b : I → Bool) := current (group a) b

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem idle_eq (u v : E → C) (p : Bool → C) (w : I → Option Bool) (b : I → Bool)
    (h : group a i = none) :
    receipt u v p a w b i = receipt u v p a w (fun _ => false) i := by
  unfold receipt
  unfold group at h
  generalize a i = L at h ⊢
  rcases L with _|(_|(_|_)) <;> first | rfl | cases h

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem task (u v : E → C) (p : Bool → C) (a : I → Tag Y E C)
    (w : I → Option Bool) (b : I → Bool) (e : E) (j : Fin (volume a e)) :
    receipt u v p a w b (row (group a) e j).val =
      if vote (group a) b e j then target Y v e else target Y u e := by
  rw [receipt,edge_iff.mp (show edge (a _) = some e from (row (group a) e j).property)]
  unfold vote
  cases b _ <;> rfl

omit [Fintype Y] [Fintype C] in
theorem switched (u v : E → C) (p : Bool → C) (a : I → Tag Y E C)
    (w : I → Option Bool) (b : I → Bool) :
    Tie.profile (receipt u v p a w b) =
      Tie.profile (receipt u v p a w (fun _ => false)) -
        Tie.div (target Y u) (target Y v) (flow a b) := by
  have h₁ (b : I → Bool) :
      Tie.profile (receipt u v p a w b) =
        (∑ i : Fiber (group a) none, Tie.point (receipt u v p a w (fun _ => false) i.val)) +
        ∑ e, ((volume a e : ℝ) • Tie.point (target Y u e) -
          (flow a b e:ℝ) • (Tie.point (target Y u e) - Tie.point (target Y v e))) := by
    rw [Tie.profile,group_sum (group a)]
    refine congrArg₂ (·+·) (sum_congr rfl fun i _ => congrArg _ (idle_eq u v p w b i.property)) ?_
    refine sum_congr rfl fun e _ => ?_
    refine Eq.trans ?_ (Tie.bins (vote (group a) b e) (target Y u e) (target Y v e))
    exact sum_congr rfl fun j _ => congrArg _ (task u v p a w b e j)
  have h₀ (e : E) : flow a (fun _ => false) e = 0 := by
    simp [flow,current,Tie.flow,Tie.tally,vote]
  simp only [h₁,h₀,Int.cast_zero,zero_smul,sub_zero,sum_sub_distrib,Tie.div]
  abel

end AH.Label
