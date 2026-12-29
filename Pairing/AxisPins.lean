module

public import Pairing.MosaicGrid
public import Pairing.PhotoWake
public import Pairing.IncomingCost
public import Pairing.TorusLayout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two nonadjacent physical sites in the first coarse cell -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Spectral Census.Group Records Sweep Sweep.Beacon Wire

variable {I X C : Type} [Fintype I] [AddCommGroup X] {δ : I → X}
    {l m n w : ℕ} (G : Grid δ (AH.side l)) {d : C → C → ℕ}

def taps (δ : I → X) (i : I) (b : Bool) := if b then δ i + δ i else 0

omit [Fintype I] in
private theorem two_height (i j : I) :
    height G j (δ i + δ i) = if i = j then 2 else 0 := by
  have hh := height_edge G j 0 i
  rw [zero_add,show height G j 0 = 0 by simp [height],zero_add] at hh
  rw [height_edge,hh]
  split <;> norm_num

private theorem two_val : (2 : AH.Coord l).val = 2 := by
  simpa using ZMod.val_natCast_of_lt (show 2 < AH.side l by unfold AH.side; omega)

theorem taps_length (i : I) :
    separation G (taps δ i true) (taps δ i false) = 2 := by
  rw [separation_swap,separation]
  simp only [taps,ite_true,Bool.false_eq_true,ite_false,sub_zero,two_height]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl,AH.rad,two_val]
    unfold AH.side
    omega
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj)]
    simp [AH.rad]
  simp

include G in
theorem taps_apart (i : I) (b : Bool) :
    ¬Photo.adjacent δ (taps δ i (!b)) (taps δ i b) := by
  have hh : separation G (taps δ i b) (taps δ i (!b)) = 2 := by
    cases b
    · exact (separation_swap ..).trans (taps_length G i)
    exact taps_length G i
  rintro (he|hn)
  · rw [he,separation_self] at hh
    contradiction
  obtain ⟨d,he⟩ := near_src hn
  have h := separation_near G (taps δ i b) (taps δ i b) d
  rw [he,hh,separation_self] at h
  contradiction

omit [Fintype I] in
theorem taps_cell (A : Atlas I C n d) (i : I) (hw : 2 < w) :
    A.locate G 0 w (taps δ i true) = A.locate G 0 w (taps δ i false) := by
  apply A.view.injective
  funext j
  rw [A.axis,A.axis]
  change parcel n w (height G j (taps δ i true - 0)) =
    parcel n w (height G j (taps δ i false - 0))
  simp only [taps,ite_true,Bool.false_eq_true,ite_false,sub_zero,two_height]
  have h₀ : height G j 0 = 0 := by simp [height]
  rw [h₀]
  split
  · simp [parcel,two_val,Nat.div_eq_of_lt hw]
  rfl

theorem taps_near (i : I) (a : AH.Coord m) :
    Beacon.length G (a,taps δ i true) (a,taps δ i false) ≤ 2 := by
  simp [Beacon.length,taps_length,AH.rad]

omit [Fintype I] in
theorem same_route (A : Atlas I C n d) {p : Bool → C} (hp : p true = p false) :
    Veil.route d p = d := by
  funext x y
  rw [Veil.route,Veil.port,Veil.port,hp,min_self,min_self,A.measure.symm y]
  exact min_eq_left (A.measure.tri ..)

end AH.Mosaic.Atlas
