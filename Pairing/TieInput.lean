module

public import Pairing.TieRecord
import Mathlib.Tactic.Ring

/-! # Pulling an unbounded input back to the original finite capacities -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

variable {u v c : E → ℤ} {x y' : E → Off}

def product (F : Finset E) (c u : E → ℤ) :=
  ∏ e ∈ Fᶜ, packet (G.n e) G.h G.δ G.ζ (c e) (u e)

def entry (r : Input E) :=
  if start G r.1 r.2.1 ∧ K.allowed G r.1 r.2.2 then
    K.fixedRate G r.2.1 r.1 * product G r.1 r.2.1 r.2.2 else 0

def present (c v u : E → ℤ) (T : Finset E) (J : Finset I) : Trace E I :=
  (c+v,T,J,offsets v u)

variable {G K}
omit [Fintype I] in
theorem keep.fixed (h : K.keep G F u v T J) (he : e ∈ F) : v e = 0 ∧ u e = 0 := by
  rw [← h.2.1] at he
  exact Prod.mk.inj (h.1.2.2.1 e he)

omit [Fintype I] in
theorem keep.output (h : K.keep G F u v T J) (hc : start G F c) : c+v ∈ base G.n := by
  rw [within]
  intro e
  by_cases he : e ∈ F
  · simpa only [Pi.add_apply,(h.fixed he).1,add_zero] using (within G.n c).mp hc.1 e
  exact (coeff_pos ..).mp (G.gap.inner (hc.2 e (mem_compl.mpr he)) (h.2.2 e))

omit [Fintype I] in
theorem keep.record (h : K.keep G F u v T J) (c : E → ℤ) :
    K.record (present c v u T J) = (F,c,u) := by
  simp [present,Kit.record,offsets,h.2.1]

theorem keep.entry_eq (h : K.keep G F u v T J) (hc : start G F c) :
    K.entry G (F,c,u) = K.history G (present c v u T J) := by
  have ht := h.output hc
  have ha : K.allowed G F u := ⟨v,T,J,h⟩
  simp only [entry,history,present,hc,ha,ht,and_self,ite_true]
  rw [K.cancel G ht h.1,h.2.1,K.fixedRate_congr G (t := c+v) (y := c)
    (fun e he => by simp [(h.fixed he).1])]
  refine congrArg (_ * ·) (prod_congr rfl fun e he => ?_)
  have hr : G.trueRange e ((c+v) e) (offsets v u e) := by
    simp only [Dial.trueRange,Pi.add_apply,offsets,add_sub_cancel_right]
    exact ⟨hc.2 e he,h.2.2 e⟩
  rw [Dial.free,ite_eq_left hr]
  simp only [offsets,Pi.add_apply,add_sub_cancel_right]

theorem recovers (h : K.history G (t,T,J,x) ≠ 0) :
    K.entry G (K.record (t,T,J,x)) = K.history G (t,T,J,x) := by
  have he := (K.kept G h).entry_eq (K.started G h)
  have ht : (fun e => t e - (x e).1) + (fun e => (x e).1) = t :=
    funext fun e => sub_add_cancel ..
  unfold present at he
  rw [ht] at he
  exact he

theorem onto : support (K.entry G) ⊆ K.record '' support (K.history G) := by
  rintro ⟨F,c,u⟩ hh
  change K.entry G (F,c,u) ≠ 0 at hh
  by_cases he : start G F c ∧ K.allowed G F u
  · obtain ⟨v,T,J,h⟩ := he.2
    exact ⟨present c v u T J, fun hz => hh ((h.entry_eq he.1).trans hz),h.record c⟩
  exact False.elim (hh (ite_eq_right he))

end Kit
end AH.Tie
