module

public import Pairing.HazeLeash
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the two endpoints of every visible determinant read -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

namespace Layout
variable {M} (L : M.Layout d k)

def namesAt (x : C) (r : ℕ) := univ.filter fun i => d (L.origin i) x ≤ r

omit [Fintype C] in
theorem extent (s : Spot C) :
    M.watch L.span s ⊆ L.namesAt s.2 (2*s.1) ×ˢ L.namesAt s.2 (2*s.1) := by
  intro e he
  obtain ⟨hs,hv⟩ := M.watches.mp he
  have hx := L.seen hv
  have he := L.metric.tri (L.origin e.2) (L.origin e.1) s.2
  rw [L.metric.symm (L.origin e.2) (L.origin e.1)] at he
  simp only [span] at hx hs
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    mem_filter.mpr ⟨mem_univ _,by omega⟩⟩

omit [Fintype C] in
theorem count {b : ℝ} (hn : ∀ x r, ((L.namesAt x (2*r)).card:ℝ) ≤ b^(r+1))
    (s : Spot C) : ((M.watch L.span s).card:ℝ) ≤ (b^2)^Veil.rad s := by
  have hc := card_le_card (L.extent s)
  rw [card_product] at hc
  have he := mul_self_le_mul_self (Nat.cast_nonneg _) (hn s.2 s.1)
  rw [← sq (b ^ (s.1+1)),← pow_mul,Nat.mul_comm (s.1+1) 2,pow_mul,← Nat.cast_mul] at he
  exact le_trans (Nat.cast_le.mpr hc) he

end Layout
end Deck
end AH.Fibre
