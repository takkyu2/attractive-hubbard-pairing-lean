module

public import Pairing.GridProbe
public import Pairing.DeterminantLimit
import Mathlib.Tactic.Positivity

/-! # Absolute minor bounds for the very same inverse used at the exterior -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open Records Wire Wire.Many

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n k : ℕ}

def nodes (I : Type) [Fintype I] (v : Fin k → Fin n) (x : Fin k → X) :=
  fun j => (tick (width X I) (v j),x j)

theorem read_minor (T : Record X n) (v w : Fin k → Fin n) (x y : Fin k → X)
    (hd : ∀ a b, v a ≠ w b) :
    ((spacetime δ t U μ β i T)⁻¹.submatrix (nodes I v x) (nodes I w y)) =
    -probesMatrix (board δ t U μ β i T) v w x y := by
  ext a b
  exact grid_entry δ t U μ β i T _ _ (hd a b) _ _

theorem grid_partition :
    Tendsto (fun n => ∑ T : Record X n, mass U β T * (spacetime δ t U μ β i T).det^2)
      atTop (𝓝 (Z δ t U μ β)) := by
  simpa only [grid_value] using! partition_limit δ t U μ β i

variable {δ t U β} {ε R : ℝ}

theorem spatial_moment (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ)
    (hβ : 0 < β) (hR : 0 < R) (hc : 512*Fintype.card I*t*R ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (v w : Fin k → Fin (side n)) (x y : Fin k → X)
      (p : Node n X → ℝ), N = side n → side n = m+m →
      Function.Injective v → Function.Injective w → (∀ a b, v a ≠ w b) →
      Smooth δ p (dt N * β * U/4) R →
      (∑ T : Record X (side n), |mass U β T| * (spacetime δ t U μ β i T).det^2 *
        |((spacetime δ t U μ β i T)⁻¹.submatrix (nodes I v x) (nodes I w y)).det|) ≤
      2*Z δ t U μ β * 32^k * attenuation p v w x y + ε := by
  filter_upwards [sampled i k hs ht hU μ hβ hR hc hε] with N h n m v w x y p hn hm hv hw hd hp
  simpa only [read_minor _ _ _ _ _ _ _ _ _ _ _ hd,Matrix.det_neg,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,grid_value,accepted,probMass] using!
    h n m v w x y p hn hm hv hw hd hp

end AH.Sweep
