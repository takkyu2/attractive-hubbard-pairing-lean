module

public import Pairing.UnfoldLocal
public import Pairing.WeightedWord

/-! # Collapse any subset of the data before bounding the Euler traces -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Records

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype σ] [DecidableEq σ]
  (δ : I → X) (t U μ β : ℝ) (i : I)

def tape {n : ℕ} (T : Record X (side n)) : Tape n X := T ∘ (Wire.zIndex n).symm

def readout {n : ℕ} (g : Coord n → Mark X → σ) (T : Record X (side n)) :=
  fun k => g k (tape T k)

theorem coarse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (g : Coord n → Mark X → σ) (f : (Coord n → σ) → ℝ),
      N = side n → (∀ R, |f R| ≤ 1) →
    |(∑ T, f (readout g T) * (mass U β T * (Sweep.spacetime δ t U μ β i T).det ^ 2)) -
      ∑ R, f R * (Wire.cycleProd (fun k =>
        ∑ q, if g k q = R k then raw δ t U μ β (dt (side n)) q else 0)).trace| ≤ ε := by
  filter_upwards [coupled δ t U μ β i hε] with N h n g f hn hf
  rw [← marginal,← Equiv.sum_comp ((Wire.zIndex n).arrowCongr (Equiv.refl (Mark X)))]
  have hk := h n (f ∘ readout g) hn (fun _ => hf _)
  simpa only [Wire.cycleProd,atWord,readout,tape,Function.comp_def,Equiv.arrowCongr_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply] using! hk

end AH.Census
