module

public import Pairing.Paths

/-! # A walk specified by its spacetime curve, independently of the intervening pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}
  {E : Finset σ} {l r : κ → σ}

variable {u : Fin (n+1)} {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}


def follows (γ : Fin (n+1) → X) : Placed n X → Prop
  | .quiet a _ => ∀ t, a.lo < t → t ≤ a.hi → γ t = a.site
  | .move a b => ∃ q, a.lo < q ∧ q < a.hi ∧ b.lo < q ∧ q < b.hi ∧
      ∀ t, b.lo < t → t ≤ a.hi → γ t = if t ≤ q then b.site else a.site

variable {P : Placed n X} {γ : Fin (n+1) → X} {z : Grid n X}

theorem follows.positive (h : follows γ P) : P.enters.1 < P.leaves.1 := by
  cases P with
  | quiet a p => exact a.lt
  | move a b => obtain ⟨_,_,h₁,h₂,_⟩ := h; exact h₂.trans h₁

theorem follows.exit (h : follows γ P) : γ P.leaves.1 = P.leaves.2 := by
  cases P with
  | quiet a p => exact h _ a.lt le_rfl
  | move a b =>
    obtain ⟨q,_,h₁,h₂,_,he⟩ := h
    exact (he _ (h₂.trans h₁) le_rfl).trans (ite_eq_right (not_le_of_gt h₁))

theorem follows.pin {p : Bool} (h : follows γ P) (hv : P.valid R)
    (hl : P.enters.1 < z.1) (hr : z.1 ≤ P.leaves.1)
    (hz : R z.1 = some (z.2,p)) (he : γ z.1 = z.2) : P.leaves = z := by
  have last (h₀ : z.1 = P.leaves.1) : P.leaves = z :=
    Prod.ext h₀.symm (h.exit.symm.trans ((congrArg γ h₀.symm).trans he))
  by_cases h₁ : z.1 = P.leaves.1
  · exact last h₁
  have h₂ := lt_of_le_of_ne hr h₁
  cases P with
  | quiet a b =>
    change a.BoundedBy R b b at hv
    have ha : a.site = z.2 := (h z.1 hl hr).symm.trans he
    exact (hv.middle _ hl h₂ p (by unfold atPin; rw [ha]; exact hz)).elim
  | move a b =>
    obtain ⟨q,hq,h₃,h₄,h₅,h⟩ := h
    have ha := (h z.1 hl hr).symm.trans he
    split at ha
    · rename_i he'
      exact (hv.2.1.middle _ hl (he'.trans_lt h₅) p (by unfold atPin; rw [ha]; exact hz)).elim
    rename_i he'
    exact (hv.1.middle _ (hq.trans (lt_of_not_ge he')) h₂ p
      (by unfold atPin; rw [ha]; exact hz)).elim

namespace Paths

variable (p : Paths A u m v)
include p

theorem rising (i : κ) : StrictMono (fun a => (A (v i a)).enters.1) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro a
  exact (p.positive _ _).trans_eq (congrArg Prod.fst (p.link i a))

theorem intervals (i : κ) (t : Fin (n+1))
    (hl : u < t) (hr : t ≤ (A (finish v i)).leaves.1) :
    ∃ a, (A (v i a)).enters.1 < t ∧ t ≤ (A (v i a)).leaves.1 := by
  suffices ∀ a, t ≤ (A (v i a)).leaves.1 →
      ∃ b, (A (v i b)).enters.1 < t ∧ t ≤ (A (v i b)).leaves.1 from this _ hr
  intro a
  induction a using Fin.induction with
  | zero => exact fun h => ⟨_,(p.left i).trans_lt hl,h⟩
  | succ a ih =>
    intro h
    rcases lt_or_ge (A (v i a.succ)).enters.1 t with hv|hv
    · exact ⟨_,hv,h⟩
    rw [← p.link] at hv
    exact ih hv

theorem before (i : κ) (a : Fin (m i+2)) (h : v i a ∉ Set.range (finish v)) :
    (A (v i a)).leaves.1 ≤ (A (finish v i)).enters.1 := by
  revert h
  refine Fin.lastCases (fun h => (h ⟨i,rfl⟩).elim) (fun k _ => ?_) a
  rw [p.link]
  exact (p.rising i).monotone (Fin.le_last k.succ)

end Paths
end AH.Wick.Clock
