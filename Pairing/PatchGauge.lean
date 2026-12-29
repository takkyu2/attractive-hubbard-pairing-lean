module

public import Pairing.GaugeAverage
public import Pairing.PatchCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common endpoint translations in an annular gauge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]

def modified (δ : I → X) (t U μ β : ℝ) (u : X → ℝ) :=
  total (electric δ t U μ (boosted δ u)) β

theorem average_aux {Y : Type} [Fintype Y] [Nonempty Y] (δ : I → X)
    (t U μ β : ℝ) (v : X → ℝ) (x y : X) (e : Y → X) {p k q : ℝ}
    (hp : 0 < p) (hk : 1 ≤ k)
    (hf : ∀ i, 2*(v (x+e i)-v (y+e i)) = q)
    (hm : ∀ z, avg δ t U μ β (momentOp (fun i => z+e i)) ≤ (p * Fintype.card Y)^2)
    (hg : modified δ t U μ β (v+v) ≤ k * Z δ t U μ β) :
    G δ t U μ β x y ≤ Real.exp q * (p*k) :=
  average_gauge δ t U μ β v x y e hp hk hf hm hg

variable {n : ℕ} {K t U ν β : ℝ}
local notation "m" => chem 2 t U ν

theorem averaged_upper (h : Region t U ν β) (hk : 4 ≤ K) (hw : width0 K ν ≤ side n)
    (v : Plane n → ℝ) (x y : Plane n) {k q : ℝ} (hk' : 1 ≤ k)
    (hf : ∀ i : Plane (index K ν), 2*(v (x+lift n i)-v (y+lift n i)) = q)
    (hg : modified (square n) t U m β (v+v) ≤ k * Z (square n) t U m β) :
    G (square n) t U m β x y ≤ Real.exp q * (100000 * target K ν * k) := by
  have hp : 0 < target K ν := mul_pos h.hν (zero_lt_one.trans_le (one_le_logCell hk h.hν h.one))
  apply average_aux (square n) t U m β v x y (lift n) (by positivity) hk' hf _ hg
  intro z
  rw [card_plane,Nat.cast_pow]
  exact patch_moment h hk hw z

end AH.Block
