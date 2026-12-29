module

public import Pairing.TieDial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen and the undisturbed branches of each edge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

namespace Dial
variable (G : Dial E)

def still (e : E) (x : Off) := if x = 0 then (G.baseline e x)⁻¹ else 0
def plain (e : E) (j : ℤ) (x : Off) :=
  if x.1 = x.2 ∧ x.2 ∈ core G.h then G.free e j x / G.baseline e x else 0
def openMass (e : E) (j : ℤ) := ∑ u ∈ core G.h, slice (G.n e) G.h G.m G.R G.δ G.ζ j u

omit [Fintype E] in
theorem still_eq (e : E) (x : Off) :
    G.baseline e x * G.still e x = if x = 0 then 1 else 0 := by
  unfold still
  split
  · exact mul_inv_cancel₀ (G.pos ..).ne'
  exact mul_zero _

omit [Fintype E] in
theorem free_eq (e : E) (j u : ℤ) (hu : u ∈ core G.h) :
    G.free e j (u,u) = slice (G.n e) G.h G.m G.R G.δ G.ζ j u := by
  have hv := (core_iff.mp hu).trans (Int.ofNat_le.mpr G.sep)
  simp only [free,trueRange,slice,hv,and_true]

omit [Fintype E] in
theorem plain_eq (e : E) (j : ℤ) (x : Off) :
    G.baseline e x * G.plain e j x =
      if x.1 = x.2 ∧ x.2 ∈ core G.h then G.free e j x else 0 := by
  unfold plain
  split
  · exact mul_div_cancel₀ _ (G.pos ..).ne'
  exact mul_zero _

theorem still_pays (e : E) : Pays G.baseline (fun x => G.still e (x e)) 1 := by
  refine Pays.single G.law e _ (fun x => ite_nonneg (inv_nonneg.mpr (G.pos ..).le)
    le_rfl) ?_
  simp only [still_eq]
  exact hasSum_ite_eq (0:Off) 1

theorem plain_pays (e : E) (j : ℤ) :
    Pays G.baseline (fun x => G.plain e j (x e)) (G.openMass e j) := by
  refine Pays.single G.law e _ (fun x => ite_nonneg (div_nonneg (G.free_nn ..)
    (G.pos ..).le) le_rfl) ?_
  simp only [plain_eq]
  let f (u : ℤ) : Off := (u,u)
  have hi : Injective f := fun u v h => congrArg Prod.fst h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro x hx
    exact ite_eq_right fun h => hx ⟨x.2,Prod.ext h.1.symm rfl⟩
  · unfold openMass
    rw [← sum_congr (show core G.h = core G.h from rfl) (fun u hu => G.free_eq e j u hu)]
    simp only [Function.comp_def,f,true_and]
    have he : ∑ u ∈ core G.h, G.free e j (u,u) =
        ∑ u ∈ core G.h, if u ∈ core G.h then G.free e j (u,u) else 0 :=
      sum_congr rfl fun _ hu => (ite_eq_left hu).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero (fun _ hu => ite_eq_right hu)

end Dial
end AH.Tie
