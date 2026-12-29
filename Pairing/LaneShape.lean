module

public import Pairing.LaneSheet
public import Pairing.LaneWidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local geometry and clash tests on raw, unnormalized trajectory weights -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

namespace Data
variable (L : Data u v p b η)

open Deck.Layout Veil

structure Local (L : Data u v p b η) (ρ : C → C → ℕ) (k N : ℕ) : Prop where
  dist : L.dist = ρ
  reach : ∀ i x, L.G i x → ρ (L.origin i) x ≤ k
  names : ∀ x, (univ.filter fun i => L.origin i = x).card ≤ N
  ends : ∀ x, (univ.filter fun y => L.d y = x).card ≤ N
  once : Injective fun e => (L.g.left e,L.g.right e)
  close : ∀ e, ρ (L.origin (L.g.left e)) (L.origin (L.g.right e)) ≤ k
  short : ∀ i y s, (∑ f, L.W i ⟨y,s⟩ f) ≠ 0 → ρ (L.d y) (L.origin i) ≤ k
  menu : ∀ e y y', (y,y') ∈ L.g.menu e →
    (∑ f, L.W (L.g.left e) y f) ≠ 0 ∧ (∑ f, L.W (L.g.right e) y' f) ≠ 0

namespace Local
variable {L} {ρ : C → C → ℕ} (h : L.Local ρ k N) (hm : Veil.Measure ρ)

def layout (h : L.Local ρ k N) (hm : Veil.Measure ρ) : L.deck.Layout ρ k where
  origin := L.origin
  metric := hm
  reach := h.reach
  order i j j' he := by
    rw [← h.dist]
    exact Ranking.lower (f := fun t => L.dist (L.origin i) (L.origin t)) he.le

omit [Fintype C] in
theorem links (hb : 0 < b) : (h.layout hm).Links := by
  refine ⟨h.once,h.close,fun i y s he => h.short i y s ((amount_ne hb).mp he),?_⟩
  intro e l hl
  obtain ⟨hl,hr⟩ := h.menu e l.1 l.2 hl
  exact mem_product.mpr ⟨active_mem.mpr ((amount_ne hb).mpr hl),
    active_mem.mpr ((amount_ne hb).mpr hr)⟩

end Local
end Data
end AH.Fibre.Lane
