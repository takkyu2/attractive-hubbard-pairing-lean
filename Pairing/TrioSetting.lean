module

public import Pairing.TrioTiming
public import Pairing.PhotoPanel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Enlarging error allowances after deleting and refilling a bounded family of paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}

variable {a m N M K A h k' : ℕ} {b' H η ν β μ t' U D₀ R : ℝ}
    {i₀ j₀ : Fin p} {δ : I → X}

variable {F} (z : (F.Timing δ t' U μ β ν η H D₀ R b' i j K L h a m k' A))
include z

theorem Timing.setting [Fintype J] {B : Type} [Fintype B] {ϕ : B → Slot p}
    {S : Finset (Coord n)} (g : Ribbon S (F.bins ∘ ϕ) L) (hw : Group.width f M) (u : ℕ) :
    Photo.Setting δ f S (F.bins ∘ ϕ) (K+u) L h M t' U β ν η ((2:ℝ)^u*H) D₀ := by
  have hh : H ≤ (2:ℝ)^u*H := le_mul_of_one_le_left z.length (one_le_pow₀ (by norm_num))
  have hs : S ⊆ F.full.indices := by
    rw [← g.fill.2]
    exact biUnion_subset.mpr fun b _ => (z.band.dis ()).sub (ϕ b)
  have h₀ := z.bounds
  refine ⟨h₀.ht,h₀.hu,h₀.hβ,h₀.hn,h₀.hv,z.accuracy,z.small,hw,h₀.hsim,z.fine,h₀.hgap,g,
    z.length.trans hh,?_,fun b => z.band.floor () (ϕ b),?_⟩
  · refine le_trans ?_ (z.band.length.trans hh)
    unfold duration
    have ht := h₀.hu
    have hb := h₀.hβ
    unfold dt scale
    gcongr
  · intro b
    rw [pow_add,mul_comm ((2:ℝ)^K),mul_assoc,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (z.band.cap () (ϕ b)) (by positivity)

end AH.Census.Group.Trio
