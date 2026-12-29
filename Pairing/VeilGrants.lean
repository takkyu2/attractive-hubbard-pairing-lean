module

public import Pairing.VeilGrouped
public import Pairing.CubeTotal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From arbitrary subset bounds to joint bounds on spatially separated witnesses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable {R : Type} {U : Spot C → Finset R} {P : Ω → Spot C → R → Prop}
    {w : Spot C → R → ℝ}

variable {h : R → ℝ} {L : Ω → Finset R}
open Cubic

theorem amplify (hL : Grants μ L a h) (ha : 1 ≤ a) (hn : ∀ i, 0 ≤ h i) :
    Grants μ L 1 (fun i => a*h i) := by
  intro F
  by_cases hf : F.Nonempty
  · rw [prod_mul_distrib,prod_const,one_mul]
    exact (hL _).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ ha hf.card_pos.ne')
      (prod_nonneg fun _ _ => hn _))
  rw [not_nonempty_iff_eq_empty.mp hf,prod_empty,mul_one]
  exact (μ.mono fun _ => bit_le _).trans_eq (μ.const 1)

theorem spatial (hd : Measure d) (place : R → C)
    (hu : ∀ s, ∀ z ∈ U s, d (place z) s.2 ≤ rad s)
    (hh : Grants μ L 1 h) (hn : ∀ z, 0 ≤ h z)
    (he : ∀ s, ∑ z ∈ U s, h z ≤ p ^ rad s) :
    Joint μ d (marked U (fun o _ z => z ∈ L o)) p := by
  refine grouped (w := fun _ z => h z) (fun _ _ _ => hn _) he ?_
  intro S hs i
  let f : ↥S → R := fun j => (i j).val
  have hi : Injective f := different hd place hu hs i
  have hv := hh (univ.image f)
  rw [one_mul,prod_image hi.injOn] at hv
  refine (μ.mono fun o => bit_mono ?_).trans hv
  intro h z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact h j

end AH.Veil
