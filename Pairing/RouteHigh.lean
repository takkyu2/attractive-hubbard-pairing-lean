module

public import Pairing.RouteMap
import Mathlib.Tactic.Linarith

/-! # Revealing only those near-boundary flags read in both routes -/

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

def high (A : Finset E) (N : E → ℕ) (k : ℕ) (t : E → ℤ) :=
  A.filter fun e => t e ∉ centers (N e) 2 k

omit [Fintype E] in
theorem high_iff : e ∈ high A N k t ↔ e ∈ A ∧ t e ∉ centers (N e) 2 k :=
  mem_filter

omit [Fintype E] in
theorem high_shift (hp : ∀ e, |p e| ≤ 1) {z : E → ℤ} (he : t = z+p) :
    high A N k t ⊆ high A N (k+1) z := by
  subst t
  intro e hm
  obtain ⟨ha,hn⟩ := high_iff.mp hm
  refine high_iff.mpr ⟨ha,fun hh => hn ?_⟩
  have h₁ := abs_le.mp (hp e)
  rw [centers,mem_Icc] at hh ⊢
  rw [Pi.add_apply]
  omega

omit [Fintype E] in
theorem high_agree (h : t e = t' e) : e ∈ high A N k t ↔ e ∈ high A N k t' := by
  rw [high_iff,high_iff,h]

def covers (M : Map n u v a b) (A : Finset E) :=
  ∀ e, e.1 ∉ M.holes → tip e ∉ M.holes → M.wire e ∈ A

omit [Fintype E] in
theorem covered (h : covers M A) (S : Finset E) : M.roads S ⊆ A := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := M.mem_edges.mp he
  exact h f (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2

structure Sent (M : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ)
    (t p : E → ℤ) : Prop where
  avail : covers M A
  openRoad : M.ok (high A N k t)
  choice : p = M.route (high A N k t)

namespace Sent

variable (h : Sent M A N k t p)
include h

theorem path : Path u v a b (M.roads (high A N k t)) p := h.choice.symm ▸ M.path h.openRoad

theorem unit_steps (e : E) : |p e| ≤ 1 := h.path.2.1 _

theorem middle (he : p e ≠ 0) : t e ∈ centers (N e) 2 k := by
  have hr := h.path.2.2 (on_path.mpr he)
  have hn := disjoint_left.mp (M.roads_out _) hr
  exact not_not.mp fun h' => hn (high_iff.mpr ⟨covered h.avail _ hr,h'⟩)

theorem surveyed (hs : high A N k t ⊆ W) : support p ⊆ M.ask W :=
  h.path.2.2.trans (M.survey hs)

end Sent

end AH.Route
