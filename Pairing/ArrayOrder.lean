module

public import Pairing.ArrayPulse
public import Pairing.PinOrder

/-! # The log determinant of a physical submatrix with disjoint pin intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.ArrayCore
open GibbsTrace

variable {n : ℕ} {X σ : Type} [LinearOrder σ] {R : Pins n X}
  {L : SqR (Grid n X)} {A : σ → Placed n X}

def calm (L : SqR (Grid n X)) (A : σ → Placed n X) : Finset (Entry L A) :=
  univ.filter fun i => (pieces L A (x L A i).1).charged = false ∧
    (pieces L A (y L A i).1).charged = false

theorem row_time (i : Entry L A) : (origin L A (y L A i)).1 = i.val :=
  moment _ _ i

theorem nonzero (i : Entry L A) :
    L (origin L A (y L A i)) (position L A (x L A i)) ≠ 0 :=
  persists (valueAt_ne _ _ i)

variable (ht : Timed R L)
include ht

theorem col_time (i : Entry L A) : (position L A (x L A i)).1 = i.val :=
  (ht.localTime _ _ (nonzero i)).1.symm.trans (row_time i)

theorem unmarked (i : Entry L A) : R i.val = none :=
  (row_time i) ▸ (ht.localTime _ _ (nonzero i)).2

variable (h : Tiled R L A)
include h

theorem Tiled.internal (i : Entry L A) :
    (pieces L A (y L A i).1).internal (y L A i).2 :=
  Placed.internal_of L (h.valid _) _ (ht.localTime _ _ (nonzero i)).2

theorem Tiled.temporal (i : Entry L A) (hi : i ∈ calm L A) (j : Entry L A) :
    sync (pieces L A) (x L A i) (y L A j) (i ≤ j) := by
  intro s u v hx hy
  have hp := (mem_filter.mp hi).2.1
  have ha := col_time ht i
  have hb := row_time j
  rw [hx] at hp ha
  rw [hy] at hb
  change ( (A s).target L u).1 = i.val at ha
  change ( (A s).source L v).1 = j.val at hb
  exact Placed.order L (h.valid s) hp u v (ha.symm ▸ unmarked ht i)
    (hb.symm ▸ unmarked ht j) (by rw [ha,hb]; rfl)

variable [Fintype σ] {r p : ℝ}

theorem Tiled.log_estimate (hr : 1 ≤ r) (hp : 0 ≤ p) (hs : 2 * (r * p) ≤ 1)
    (hv : ∀ s, Piece.regular r (pieces L A s))
    (hm : ∀ s, ∑ i ∈ portsAt (pieces L A) (y L A) s,
      price (pieces L A) (x L A) (y L A) (w L A) r i ≤ p) :
    (pulled L A (backbone R + L)).det ≠ 0 ∧
    |Real.log (pulled L A (backbone R + L)).det - ∑ s, Real.log (pieces L A s).volume -
      drift (pieces L A) (x L A) (y L A) (w L A) (calm L A)| ≤
      2*r*removed (impacted (pieces L A) (x L A)) (enhanced (pieces L A) (y L A))
        (calm L A) (w L A) r + 2*p^2 * ∑ j, |w L A j| := by
  rw [h.listed ht]
  have hh := ordered_log (pieces L A) (x L A) (y L A) (w L A) (calm L A) (r := r) (p := p) ⟨hr,hp,hs,hv,h.internal ht,
    fun i hi j _ => h.temporal ht i hi j,hm⟩
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  congr 3

end AH.Wick.Clock.ArrayCore
