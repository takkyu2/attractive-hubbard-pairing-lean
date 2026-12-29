module

public import Pairing.LensWide
public import Pairing.LensLate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attaching witnesses to cells affected at short and long distances -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Lens
variable {Y₀ : Type} [Fintype C] [Fintype Y₀]
    {g : Y₀ → Y₀ → ℕ} {loc : Y₀ → C} {Z : Finset Y₀}
    {b N M K : ℕ} {r : Y₀ × Y₀} {u : Y₀}

open Sweep.Beacon

variable (hd : Measure d) (hg : Geometry g)
  (hc : ∀ i j, d (loc i) (loc j) ≤ g i j)
  {L : Ω → Finset (Y₀ × Y₀)} {o : Ω} {x : C} {z : Y₀ × Y₀}
include hd hg hc
omit [Fintype C] in
theorem enclosed (hr : r.1 ∈ Z)
    (hx : d (loc r.1) x ≤ K * (span g r + 1))
    (hz : z ∈ L o) (he : span g r ≤ span g z)
    (hi : g r.1 z.1 ≤ 9 * (span g z + 1)) :
    ∃ l, edge d g loc Z (K+10) L o (l,x) := by
  let a := (K+9)*(span g z+1)
  have hy := hx.trans (Nat.mul_le_mul_left K (Nat.add_le_add_right he 1))
  have hb := hd.tri (loc z.1) (loc r.1) x
  have hh := hc z.1 r.1
  have ht := hg.tri z.2 z.1 r.1
  rw [hg.swap r.1 z.1] at hi
  rw [hg.swap z.2 z.1] at ht
  refine ⟨a,z,mem_filter.mpr ⟨scanning hr ?_ ?_ ?_ ?_,?_⟩,hz⟩ <;>
    simp only [rad,a,span,add_mul] at * <;> omega

variable {m : ℕ} [NeZero m] {f : (Y₀ × Y₀) → Fin m} {v : Ω → Y₀ × Y₀ → ℝ}
omit hd hc [Fintype C] [NeZero m] in
theorem nearly (hr : r.1 ∈ Z)
    (hx : d (loc r.1) x ≤ l) (hl : span g r ≤ l) (hk : l < k)
    (he : |Gate.tick (f r) - v o r| ≤ q^(l+1)) :
    close d g loc Z k q v (o,f) (l,x) := by
  refine ⟨r,mem_filter.mpr ⟨scanning hr ?_ ?_ ?_ ?_,hk⟩,he⟩ <;>
    simp only [rad,hg.self] <;> unfold span at hl <;>
    first | omega | rw [hg.swap]; omega

end Lens
end AH.Veil
