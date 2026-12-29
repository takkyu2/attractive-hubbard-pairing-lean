module

public import Pairing.RouteHigh
import Mathlib.Tactic.Abel

/-! # A common envelope for two reverse candidates and an injective binary record -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {z : E → ℤ}

def both (M L : Map n u v a b) (W : Finset E) := M.ask W ∩ L.ask W
def keys (M L : Map n u v a b) (W : Finset E) := both M L W ∩ W

structure Cross (M L : Map n u v a b) (A : Finset E) (N : E → ℕ)
    (k : ℕ) (z p q : E → ℤ) : Prop where
  one : Sent M A N k (z+q) p
  two : Sent L A N k (z+p) q

namespace Cross
variable {p' q' : E → ℤ}
variable (h : Cross M L A N k z p q)
include h
local notation "𝓦" => high A N (k+1) z

omit [Fintype E] in
theorem swap : Cross L M A N k z q p := ⟨h.two,h.one⟩

theorem first : high A N k (z+q) ⊆ 𝓦 := high_shift h.two.unit_steps rfl

theorem tested : support p ⊆ M.ask 𝓦 := h.one.surveyed h.first

theorem overlap : support p ∩ support q ⊆ both M L 𝓦 :=
  inter_subset_inter h.tested h.swap.tested

theorem same (h' : Cross M L A N k z p' q')
    (hr : ∀ e ∈ keys M L 𝓦, e ∈ high A N k (z+q) ↔ e ∈ high A N k (z+q')) : p = p' := by
  rw [h.one.choice,h'.one.choice,Map.route,Map.route]
  suffices M.roads (high A N k (z+q)) = M.roads (high A N k (z+q')) by rw [this]
  refine M.replay h.first h'.first ?_
  intro e he
  by_cases hw : e ∈ 𝓦
  · by_cases hl : e ∈ L.ask 𝓦
    · exact hr e (mem_inter.mpr ⟨mem_inter.mpr ⟨he,hl⟩,hw⟩)
    have hq : q e = 0 := not_not.mp fun hh => hl (h.swap.tested (on_path.mpr hh))
    have hq' : q' e = 0 := not_not.mp fun hh => hl (h'.swap.tested (on_path.mpr hh))
    exact high_agree (by simp only [Pi.add_apply,hq,hq'])
  exact iff_of_false (fun hh => hw (h.first hh)) (fun hh => hw (h'.first hh))

def record (M L : Map n u v a b) (A : Finset E) (N : E → ℕ)
    (k : ℕ) (z p q : E → ℤ) :=
  (keys M L (high A N (k+1) z) ∩ high A N k (z+q),
    keys M L (high A N (k+1) z) ∩ high A N k (z+p))

theorem unique (h' : Cross M L A N k z p' q')
    (hc : record M L A N k z p q = record M L A N k z p' q') :
    p = p' ∧ q = q' := by
  have he := Prod.mk.inj hc
  refine ⟨h.same h' (fun e he' => ?_),h.swap.same h'.swap (fun e he' => ?_)⟩
  · simpa only [mem_inter,he',true_and] using (Finset.ext_iff.mp he.1 e)
  rw [show keys L M 𝓦 = keys M L 𝓦 by rw [keys,keys,both,both,inter_comm (L.ask _)]] at he'
  simpa only [mem_inter,he',true_and] using (Finset.ext_iff.mp he.2 e)

end Cross
end AH.Route
