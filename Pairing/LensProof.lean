module

public import Pairing.LensImpact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A comparison can change only near the threshold -/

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
variable {m : ℕ} [NeZero m] {v : Ω → Y₀ × Y₀ → ℝ}
    {L : Ω → Finset (Y₀ × Y₀)} {x : C} {o : Ω} {f : Y₀ × Y₀ → Fin m}

def flip (θ a b : ℝ) := ¬ (a ≤ θ ↔ b ≤ θ)

theorem border {θ a b ε : ℝ} (hh : flip θ a b) (he : |a-b| ≤ ε) :
    |θ-a| ≤ ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  by_cases ha : a ≤ θ
  · have hb : θ < b := lt_of_not_ge fun hb => hh (iff_of_true ha hb)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : b ≤ θ := Classical.byContradiction fun hb => hh (iff_of_false ha hb)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem affected (hd : Measure d) (hg : Geometry g) {a : ℝ} {w : C}
    (hr : r.1 ∈ Z) (hx : d w x ≤ M) (hK : 1 ≤ K) (hk : d (loc r.1) w + M < k)
    (hh : flip (Gate.tick (f r)) (v o r) a) (he : |v o r-a| ≤ 1/2)
    (ha : K * (span g r+1) < d (loc r.1) w →
      |v o r-a| ≤ q^(d (loc r.1) w + M+1)) :
    x ∈ impact d g loc Z (K+M) k q v (o,f) := by
  have hh' := hd.tri (loc r.1) w x
  by_cases hl : K * (span g r+1) < d (loc r.1) w
  · have hu : span g r ≤ d (loc r.1) w + M :=
      le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ hK).trans
        (hl.le.trans (Nat.le_add_right _ _)))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,
      _,nearly hg hr (hh'.trans (Nat.add_le_add_left hx _)) hu hk (border hh (ha hl))⟩))
  have hy : 1/2 ≤ v o r := by
    linarith only [(Gate.tick_range (f r)).1,(abs_le.mp (border hh he)).2]
  refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,r,hr,hy,?_⟩))
  have hb : M ≤ M * (span g r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul]
  exact hh'.trans (Nat.add_le_add (le_of_not_gt hl) (hx.trans hb))

end Lens
end AH.Veil
