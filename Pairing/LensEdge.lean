module

public import Pairing.LensWide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spacetime marker estimates imply exponential bounds on separated affected cells -/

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

open Sweep.Beacon Cubic
variable {v : ℝ} {L : Ω → Finset (Y₀ × Y₀)}

variable (hd : Measure d) (hD : Growth d b)
    (hG : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256)
    (hZ : ∀ x, (Z.filter fun i => loc i = x).card ≤ N)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 3*(charge b N:ℝ)*q ≤ p)
include hd hD hG hZ hq hq' hp

theorem early (hv : 1 ≤ v) (h : 8/v ≤ q^M)
    (hh : Grants μ L 8 (fun r => Sweep.Beacon.toll v (span g r))) :
    Joint μ d (edge d g loc Z M L) p := by
  have hv' : 0 < v := by linarith
  have ht (r : Y₀ × Y₀) : 0 ≤ Sweep.Beacon.toll v (span g r) := by unfold Sweep.Beacon.toll; positivity
  refine spatial (U := wide d g loc Z M) hd (fun r => loc r.1)
    (fun s r hr => observed (mem_filter.mp hr).1)
    (amplify hh (by norm_num) ht) (fun _ => mul_nonneg (by norm_num) (ht _)) ?_
  intro s
  have hc : ((wide d g loc Z M s).card:ℝ) ≤ (charge b N:ℝ)^rad s := by
    exact_mod_cast ((card_filter_le ..).trans (count hD hG hZ s) :
      (wide d g loc Z M s).card ≤ charge b N ^ rad s)
  refine le_trans (sum_le_sum fun r hr => ?_) (Gate.price (by positivity) hq hp hc)
  exact wide_price hv hq hq' h (mem_filter.mp hr).2

theorem early_rare (hv : 1 ≤ v) (h : 8/v ≤ q^M)
    (hh : Grants μ L 8 (fun r => Sweep.Beacon.toll v (span g r)))
    (hx : ∀ o x, x ∈ X o → ∃ i, edge d g loc Z M L o (i,x)) :
    Rare μ d X p := by
  refine ⟨_,M*(univ.sup (span g) + 1),⟨?_,hx⟩,early hd hD hG hZ hq hq' hp hv h hh⟩
  rintro o s ⟨r,hr,_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self _) ((mem_filter.mp hr).2.trans
    (Nat.mul_le_mul_left M (Nat.add_le_add_right (le_sup (f := span g) (mem_univ r)) 1)))

end Lens
end AH.Veil
