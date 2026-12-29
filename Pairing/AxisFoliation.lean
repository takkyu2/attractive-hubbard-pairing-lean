module

public import Pairing.MosaicGrid
public import Pairing.MosaicStep
public import Pairing.StackForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Put the axis of the physical response first on each plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil

variable {I C B : Type} {n : ℕ} {d : C → C → ℕ}

def relabel (A : Atlas I C n d) (e : B ≃ C) (i j : I) :
    Atlas I B n (fun x y => d (e x) (e y)) where
  view := (e.trans A.view).trans (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _))
  dist_le x y r := by
    rw [A.dist_le]
    constructor
    · exact fun h k => h ((Equiv.swap i j).symm k)
    intro h k
    obtain ⟨a,ha⟩ := (Equiv.swap i j).symm.surjective k
    subst k
    exact h a

def strata (n : ℕ) (x y : QXY.Coord n × QXY.Site n) :=
  Cubic.gap x.swap y.swap

def sheet (n : ℕ) (x y : Unit × QXY.Site n) := dist x.2 y.2

def stack3 (n : ℕ) (i : Fin 3) : Atlas (Fin 3) (QXY.Coord n × QXY.Site n) n (strata n) :=
  (space n).relabel (Equiv.prodComm ..) i 0

def dropUnit (n : ℕ) : (Unit × QXY.Site n) ≃ QXY.Site n :=
  ⟨Prod.snd,fun x => ((),x),fun _ => rfl,fun _ => rfl⟩

def stack2 (n : ℕ) (i : Bool) : Atlas Bool (Unit × QXY.Site n) n (sheet n) :=
  (plane n).relabel (dropUnit n) i false

theorem relabel_view (A : Atlas I C n d) (e : B ≃ C) (i j : I) (x : B) :
    (A.relabel e i j).view x i = A.view (e x) j := by
  change A.view (e x) ((Equiv.swap i j).symm i) = _
  rw [Equiv.symm_swap,Equiv.swap_apply_left]

theorem stack3_view (i : Fin 3) (c : QXY.Coord n × QXY.Site n) :
    (stack3 n i).view c i = c.2.1 := by
  rw [stack3,relabel_view]
  rfl

theorem stack2_view (i : Bool) (c : Unit × QXY.Site n) :
    (stack2 n i).view c i = c.2.1 := by
  rw [stack2,relabel_view]
  rfl

theorem growth_along [Fintype B] [Fintype C] (e : B → C) (hi : Injective e)
    (h : Growth d 1) : Growth (fun x y => d (e x) (e y)) 1 := by
  intro x r
  exact (card_le_card_of_injOn e (fun _ hy => mem_diskAt.mpr (mem_filter.mp hy).2)
    hi.injOn).trans (h (e x) r)

theorem strata_growth (n : ℕ) : Growth (strata n) 1 :=
  growth_along (d := Cubic.gap) (Equiv.prodComm (QXY.Coord n) (QXY.Site n))
    (Equiv.prodComm _ _).injective cubic_growth

theorem sheet_growth (n : ℕ) : Growth (sheet n) 1 :=
  growth_along (d := dist) (dropUnit n) (dropUnit n).injective planar_growth

theorem strata_same (j : QXY.Coord n) (x y : QXY.Site n) :
    strata n (j,x) (j,y) = dist x y := by
  change max (dist x y) (Cubic.vertical j j) = _
  simp [Cubic.vertical]

theorem sheet_same (j : Unit) (x y : QXY.Site n) :
    sheet n (j,x) (j,y) = dist x y := rfl

theorem chart_first {K X : Type} [AddCommGroup X] {δ : I → X} {l w : ℕ}
    {d₀ : K × QXY.Site n → K × QXY.Site n → ℕ}
    (A : Atlas I (K × QXY.Site n) n d₀) (i : I) (h : ∀ c, A.view c i = c.2.1)
    (G : Spectral.Grid δ (side l)) (hm : Mesh (side l) n w) :
    Assigned.Chart (Stack.lift K Prod.fst) (Stack.lift K QXY.tip) (A.locate G 0 w)
      (side l) (fun x => (Cell.coord G 0 x i).val)
      (fun c => Mesh.origin w false c.2) (fun e => Assigned.seam false e.2) := by
  apply hm.chart false (fun x => Cell.coord G 0 x i)
  intro x
  exact (h _).symm.trans (A.axis G 0 x w i)

end AH.Mosaic.Atlas
