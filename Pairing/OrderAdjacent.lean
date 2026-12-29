module

public import Pairing.SeasonCubic
public import Pairing.SeasonSquare
public import Pairing.Distance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local pair coherence at coincident and nearest-neighbor sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}

omit [Fintype X] in
theorem step_width (g : Spectral.Grid δ (side l)) (i : I) :
    Spectral.width (g.lay.symm (δ i)) ≤ 1 := by
  rw [← g.along i,g.lay.symm_apply_apply]
  refine Finset.sup_le fun j _ => ?_
  have : Fact (1 < side l) := ⟨by unfold side; omega⟩
  by_cases h : j = i <;> simp [Spectral.axis,Spectral.dist,ZMod.val_one,h]

theorem adjacent (g : Spectral.Grid δ (side l)) (x y : X)
    (h : Photo.adjacent δ x y)
    (hs : ∀ a b, Spectral.width (g.lay.symm (b-a)) ≤ 1 → c ≤ G δ t U μ β a b) :
    c ≤ G δ t U μ β x y := by
  rcases h with rfl|⟨⟨⟨a,i⟩,p⟩,rfl,rfl⟩
  · exact hs _ _ (by simp [Spectral.width,Spectral.dist])
  have hh := hs a (a+δ i) (by rw [add_sub_cancel_left]; exact step_width g i)
  cases p
  · exact hh
  exact hh.trans_eq (G_symm δ t U μ β _ _)

theorem close_test (hh : ν ≤ 1/100000000000) {r : ℕ} (hr : r ≤ 1) :
    100000000000*(r:ℝ)^2*ν ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl|rfl
  · norm_num
  norm_num
  linarith

theorem cubic_adjacent (h : Region t U ν β) (hw : Real.sqrt (1/ν) ≤ side l)
    (hh : ν ≤ 1/100000000000) (x y : Cube l) (hxy : Photo.adjacent (AH.cubic l) x y) :
    ν / 12800000 ≤ G (AH.cubic l) t U (chem 3 t U ν) β x y :=
  adjacent (Spectral.cube l) x y hxy fun a b he => cubic_coherence l h hw a b
    (close_test hh he)

theorem square_adjacent (h : Region t U ν β) (hw : Real.sqrt (1/ν) ≤ side l)
    (hk : 4 ≤ K) (hs : (K+1)^2*ν ≤ 1)
    (hh : ν ≤ 1/100000000000) (x y : Plane l) (hxy : Photo.adjacent (square l) x y) :
    target K ν / 12800000 ≤ G (square l) t U (chem 2 t U ν) β x y := by
  apply adjacent (Spectral.plane l) x y hxy
  intro a b he
  rw [width_plane] at he
  exact planar_coherence l h hw hk hs a b (close_test hh he)

end AH.Ordered
