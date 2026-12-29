module

public import Pairing.LensSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long-radius reveal event uses a single uniform draw per ordered pair -/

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

variable [DecidableEq Y₀] {m : ℕ} [NeZero m]
local notation "Ω₀" => Gate.Draws m (Y₀ × Y₀) Ω

def near (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (k : ℕ) (s : Spot C) :=
  (scan d g loc Z s).filter fun _ => s.1 < k

def close (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (k : ℕ) (q : ℝ) (v : Ω → Y₀ × Y₀ → ℝ) (z : Ω₀) :=
  Gate.failure (near d g loc Z k) q v z

variable (hd : Measure d) (hD : Growth d b)
    (hG : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256)
    (hZ : ∀ x, (Z.filter fun i => loc i = x).card ≤ N)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 3*(charge b N:ℝ)*q ≤ p)
include hd hD hG hZ hq hq' hp

theorem late_rare (hm : 1 ≤ q^k * m) (v : Ω → Y₀ × Y₀ → ℝ)
    {A : Gate.Draws m (Y₀ × Y₀) Ω → Finset C}
    (hy : ∀ z x, x ∈ A z → ∃ i, close d g loc Z k q v z (i,x)) :
    Rare (Gate.choose μ m (Y₀ × Y₀)) d A p := by
  refine Gate.rare (site := fun r => loc r.1) hd (by positivity) hq hq' hp hm
    (fun s r hr => observed (mem_filter.mp hr).1) ?_ (fun s r hr => (mem_filter.mp hr).2) v hy
  intro s
  exact_mod_cast ((card_filter_le ..).trans (count hD hG hZ s) :
    (near d g loc Z k s).card ≤ charge b N ^ rad s)

end Lens
end AH.Veil
