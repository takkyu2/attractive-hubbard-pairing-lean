module

public import Pairing.EditionFits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Taking the refinement limit after testing both orientations of a central cut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

open Filter Topology

namespace Edition
local notation "𝕞" => Sweep.marked δ t U μ β i₀
local notation "𝕫" => Sweep.partition δ t U μ β i₀

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem mesh_limit : Tendsto AH.side atTop atTop :=
  tendsto_atTop_mono (fun i => by simp only [id_eq,AH.side]; omega) tendsto_id

theorem pair_lower {x y : X} {d : ℝ}
    (h : ∃ᶠ n in atTop, d * 𝕫 (side n) ≤ 𝕞 y x (side n) + 𝕞 x y (side n)) :
    d/2 ≤ G δ t U μ β x y := by
  have ha := (Sweep.correlation_limit δ t U μ β i₀ y x).comp mesh_limit
  rw [G_symm δ t U μ β y x] at ha
  have hb := (Sweep.correlation_limit δ t U μ β i₀ x y).comp mesh_limit
  have hc := ((Sweep.partition_limit δ t U μ β i₀).comp mesh_limit).eventually
    (lt_mem_nhds (Z_pos δ t U μ β))
  by_contra! hn
  have ht := (ha.add hb).eventually (gt_mem_nhds
    (show G δ t U μ β x y + G δ t U μ β x y < d by linarith))
  obtain ⟨n,hp,hq,hh⟩ := (h.and_eventually (hc.and ht)).exists
  change 0 < 𝕫 (side n) at hq
  change 𝕞 y x (side n) / 𝕫 (side n) + 𝕞 x y (side n) / 𝕫 (side n) < d at hh
  rw [← add_div,div_lt_iff₀ hq] at hh
  exact hh.not_ge hp

end Edition

end AH.Fibre.Lane
