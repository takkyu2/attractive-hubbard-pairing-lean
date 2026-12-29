module

public import Pairing.VeilTravel
public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Releasing the shortcut between two arbitrary pins at a volume-independent cost -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable {u : Bool → C}

theorem Joint.return_to_torus (h : Joint μ (route d u) E ((p^2)^2))
    (hm : Measure d) (hp : 0 ≤ p) (hp' : p ≤ 1) : Joint μ d E p := by
  intro S hs
  let U := around d (u false) S
  let V := around d (u true) (S \ U)
  refine divided hp (T := U) (filter_subset ..) ?_ ?_
  · exact (h _ (take_pin hm hs _ _)).trans
      (fee_mono (sq_nonneg _) (pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hp hp') (by decide)) _)
  refine divided (sq_nonneg _) (T := V) (filter_subset ..)
    (h _ (take_pin hm (hs.down sdiff_subset) _ _)) (h _ ?_)
  intro s hi t hj he
  have hh (s) (hh : s ∈ (S \ U) \ V) : rad s < port d u s.2 :=
    lt_min (gone (mem_sdiff.mp hh).1) (gone hh)
  exact lt_min (hs.down (show (S \ U) \ V ⊆ S from sdiff_subset.trans sdiff_subset) _ hi _ hj he)
    (Nat.add_lt_add (hh _ hi) (hh _ hj))

theorem Rare.release (h : Rare μ (route d u) X ((p^2)^2))
    (hm : Measure d) (hp : 0 ≤ p) (hp' : p ≤ 1) : Rare μ d X p := by
  obtain ⟨E,k,hc,hj⟩ := h
  exact ⟨E,k,hc,hj.return_to_torus hm hp hp'⟩

end AH.Veil
