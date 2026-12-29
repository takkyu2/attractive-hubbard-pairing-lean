module

public import Pairing.BandDistance
import Mathlib.Tactic.Positivity

/-! # Pin rows at a change of observation band, with the wrapped entry included -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

open Wick.Clock

variable {X : Type} {u v : Wick.Clock.Grid N X} {P : Pins N X}

theorem off_time (h : backbone P u v ≠ 0) (ht : u.1 ≠ v.1) :
    u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ u.1 = Fin.last N ∧ v.1 = 0) ∧
      |backbone P u v| ≤ 1 := by
  have hx : u.2 = v.2 := of_not_not fun h' => h (by_site h')
  refine ⟨hx,?_⟩
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change i ≠ j at ht
  change x = y at hx
  subst y
  simp only [backbone,Matrix.of_apply,spike,free_entry,diff,Clock.step,Clock.turn,
    Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq,ht,false_and,
    ite_true,ite_false,sub_zero] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem off_band {u v : Stamp (side n) a} (he : side n = side m*k) (hk : 0 < k)
    (hs : u.val+1 = v.val ∨ u = Fin.last (Depth (side n) a) ∧ v = 0) :
    rad (bandOf m k u - bandOf m k v) ≤ 1 := by
  rcases hs with h|⟨rfl,rfl⟩
  · exact band_step h
  exact wrap he hk

end AH.Sweep.Beacon
