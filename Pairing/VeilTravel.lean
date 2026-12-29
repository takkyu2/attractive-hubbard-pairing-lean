module

public import Pairing.VeilPort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Requests containing one fixed point form a singleton in a packing -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

theorem seen_sub (ht : T ⊆ S) : μ (seen E S) ≤ μ (seen E T) :=
  μ.mono fun _ => bit_mono fun h _ hi => h _ (ht hi)

theorem divided (hp : 0 ≤ p) (ht : T ⊆ S) (ha : μ (seen E T) ≤ fee (p^2) T)
    (hb : μ (seen E (S \ T)) ≤ fee (p^2) (S \ T)) : μ (seen E S) ≤ fee p S := by
  have he := (seen_sub ht).trans ha
  have hg := (seen_sub sdiff_subset).trans hb
  have hv : 0 ≤ μ (seen E S) := μ.nonneg fun _ => bit_nn _
  have hh := mul_le_mul he hg hv (fee_pos (sq_nonneg p) T)
  rw [← sq,fee,fee,mul_comm (∏ s ∈ T, (p ^ 2) ^ rad s),prod_sdiff ht] at hh
  have heq : fee (p^2) S = fee p S ^ 2 := by
    simp only [fee,← prod_pow,← pow_mul,Nat.mul_comm 2]
  exact le_of_sq_le_sq (hh.trans heq.le) (fee_pos hp _)

def around (d : C → C → ℕ) (x : C) (S : Finset (Spot C)) :=
  S.filter fun i => d i.2 x ≤ rad i

theorem take_pin (h : Measure d) (hs : pack d S) (x : C) (d' : C → C → ℕ) :
    pack d' (around d x S) := by
  intro s hs' t ht hst
  obtain ⟨hi,hi'⟩ := mem_filter.mp hs'
  obtain ⟨hj,hj'⟩ := mem_filter.mp ht
  have ha := h.tri s.2 x t.2
  rw [h.symm x t.2] at ha
  exact False.elim ((hs _ hi _ hj hst).not_ge (ha.trans (Nat.add_le_add hi' hj')))

theorem gone {x : C} (hs : s ∈ S \ around d x S) : rad s < d s.2 x :=
  lt_of_not_ge fun he => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,he⟩)

end AH.Veil
