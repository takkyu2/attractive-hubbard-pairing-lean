module

public import Pairing.MeterImpact
public import Pairing.DistributedCuts
public import Pairing.EndpointRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tile weights in the pseudometric of the two source points -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

def DirectTiles (d : Label m X → Label m X → ℕ) (b : ℝ) (k : ℕ)
    (t U μ β : ℝ) (T : Record X (side n)) (A : σ → Clock.Placed (Depth (side n) (width X I)) X) :=
  let H := lines δ t U μ β T
  ∀ s, ∀ i j : ((A s).tile H).Port,
    b ^ d (labelAt (n := n) (I := I) m k ((A s).target H i))
          (labelAt (n := n) (I := I) m k ((A s).source H j)) ≤ dilate t U

omit [Fintype σ] [LinearOrder σ] in
theorem direct_weight (hd : Geometry d) (he₀ : ∀ x y, d x y ≤ length g x y)
    (hs : DirectTiles (δ := δ) d b k t U μ β T A)
    (hb : 1 ≤ b) (hy : b ≤ Y) (z : Label m X) :
    Moderate δ T t U μ β A (fun u => (b^10)^d (π₀ u) z) (Y^10) := by
  have hpos := zero_lt_one.trans_le hb
  have h {u v : Point X I (side n)} (h : b^d (π₀ u) (π₀ v) ≤ Y) :
      (b^10)^d (π₀ u) z ≤ Y^10 * (b^10)^d (π₀ v) z := by
    apply (pow_le_pow_right₀ (one_le_pow₀ hb) (hd.tri _ (π₀ v) _)).trans
    rw [pow_add,← pow_mul,mul_comm 10,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 10) (by positivity)
  refine ⟨fun _ => by positivity,fun s i j => h (hs s i j),fun u v hp => h ?_⟩
  exact (pow_le_pow_right₀ hb ((he₀ _ _).trans (pulse_span g hp))).trans ((pow_one _).le.trans hy)

end AH.Sweep.Beacon
