module

public import Pairing.GateMix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered space-time pairs attached to a limited number of observed labels -/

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

def anchors (d : C → C → ℕ) (loc : Y₀ → C) (Z : Finset Y₀) (s : Spot C) :=
  Z.filter fun u => d (loc u) s.2 ≤ rad s

def bundle (g : Y₀ → Y₀ → ℕ) (s : Spot C) (u : Y₀) :=
  let W := diskAt g u (2*rad s)
  W ×ˢ W

def scan (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (s : Spot C) :=
  ((anchors d loc Z s).biUnion (bundle g s)).filter fun r => d (loc r.1) s.2 ≤ rad s

omit [Fintype C] in
theorem observed (hr : r ∈ scan d g loc Z s) : d (loc r.1) s.2 ≤ rad s :=
  (mem_filter.mp hr).2

omit [Fintype C] in
theorem scanning (hu : u ∈ Z) (hc : d (loc u) s.2 ≤ rad s) (ha : d (loc r.1) s.2 ≤ rad s)
    (he : g r.1 u ≤ 2*rad s) (hf : g r.2 u ≤ 2*rad s) :
    r ∈ scan d g loc Z s :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hc⟩,
    mem_product.mpr ⟨mem_diskAt.mpr he,mem_diskAt.mpr hf⟩⟩,ha⟩

omit [Fintype C] in
theorem disk_count (hg : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256) (u : Y₀) (n : ℕ) :
    (diskAt g u n).card ≤ 256*2^n := by
  have hh : (diskAt g u n).card * (1/2:ℝ)^n ≤ 256 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun j hj => pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (mem_diskAt.mp hj)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans (hg u)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hh
  exact_mod_cast hh

end Lens
end AH.Veil
