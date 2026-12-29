module

public import Pairing.LensBox
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A geometric bound on the number of possible tests per witness ball -/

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

def charge (b N : ℕ) := rate b N ^ 2 * (256*2^2)^2

omit [Fintype Y₀] in
theorem anchor_count (hd : Growth d b)
    (hz : ∀ x, (Z.filter fun i => loc i = x).card ≤ N) (s : Spot C) :
    (anchors d loc Z s).card ≤ (rate b N ^ 2)^rad s := by
  have he : anchors d loc Z s ⊆
      (diskAt d s.2 (2*rad s)).biUnion fun x => Z.filter fun i => loc i = x := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨loc i,mem_diskAt.mpr (h'.trans (by omega)),mem_filter.mpr ⟨h,rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ((sum_le_sum fun x _ => hz x).trans ?_))
  rw [sum_const,smul_eq_mul,← pow_mul]
  exact (Nat.mul_le_mul_right _ (hd _ _)).trans ((bounds _ _ _).trans
    (Nat.pow_le_pow_right (by unfold rate; positivity) (by unfold rad; omega)))

omit [Fintype C] in
theorem bundle_count (hg : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256) (s : Spot C) (u : Y₀) :
    (bundle g s u).card ≤ ((256*2^2)^2)^rad s := by
  have hx : 256 ≤ (256:ℕ)^rad s := le_self_pow₀ (by norm_num) (by unfold rad; omega)
  have hu := (disk_count hg u (2*rad s)).trans (Nat.mul_le_mul_right _ hx)
  rw [pow_mul,← mul_pow] at hu
  unfold bundle
  dsimp only
  rw [card_product,← pow_mul,Nat.mul_comm 2 (rad s),pow_mul,sq,Nat.mul_comm (rad s) 2]
  exact Nat.mul_le_mul hu hu

theorem count (hd : Growth d b) (hg : ∀ x, ∑ y, (1/2:ℝ)^g y x ≤ 256)
    (hz : ∀ x, (Z.filter fun i => loc i = x).card ≤ N) (s : Spot C) :
    (scan d g loc Z s).card ≤ charge b N ^ rad s := by
  refine (card_filter_le ..).trans (card_biUnion_le.trans
    ((sum_le_sum fun u _ => bundle_count hg s u).trans ?_))
  rw [sum_const,smul_eq_mul,charge,mul_pow (rate b N ^ 2) _ (rad s)]
  exact Nat.mul_le_mul_right _ (anchor_count hd hz s)

end Lens
end AH.Veil
