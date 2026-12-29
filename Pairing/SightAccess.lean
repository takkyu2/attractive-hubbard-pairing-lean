module

public import Pairing.SightScreen
public import Pairing.SightRoute
public import Pairing.MeshAccess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Access to any submatrix with both labels in the tested region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}
variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
  {e : Ω → Label m X} {v w : κ → Point X I (side n)}

local notation "W₀" => Matrix.submatrix (envelope d b) e e

theorem Lit.access {C : ℝ} (hd : Geometry d) (hp : Profile (envelope d b) C)
    (ht : 0 < t) (hβ : 0 < β) (hb : 0 < b) (he : Function.Injective e)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hH : ∀ z, Lit δ t β b k d T A (e z)) :
    Profile W₀ C ∧
    Access W₀ (leftAt δ t β k T v e) (rightAt δ t β k T w e)
      ((A⁻¹.map abs).submatrix w v) (8*expense t β b m) := by
  refine ⟨hp.part he,?_⟩
  exact access_restrict (l := fun z => edgeMeasure (tail δ) t β k T (e z))
    (r := fun z => edgeMeasure (head δ) t β k T (e z)) hv hw
    (fun z => (edgeMeasure_contact ht hβ _ _).nn) (fun z => (edgeMeasure_contact ht hβ _ _).nn)
    (Controls.reflect (fun _ _ => abs_nonneg _)) (by unfold expense; positivity)
    (fun x y => Lit.pair hd hb (.inl (hH x)) _ _ (.inr rfl) (.inl rfl))

end AH.Sweep.Beacon
