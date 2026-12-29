module

public import Pairing.PhotoCharge
public import Pairing.OrderedBin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time intervals and the small-coupling limit of the cut cost -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "𝓥" => Fin (side n)

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

variable {N : ℕ}

theorem of_ribbon [Fintype B] (r : Ribbon S D L) : straight S := by
  let R := univ.filter fun u : 𝓥 => Wire.zIndex n u ∈ S
  have hm (u : 𝓥) : u ∈ R ↔ Wire.zIndex n u ∈ S := by simp [R]
  by_cases he : R.Nonempty
  · let a := R.min' he
    let b := R.max' he
    have ha : Wire.zIndex n a ∈ S := (hm _).mp (min'_mem R he)
    have hb : Wire.zIndex n b ∈ S := (hm _).mp (max'_mem R he)
    refine ⟨a.val,b.val+1,fun u => ⟨fun hu => ?_,?_⟩⟩
    · have h₁ : a ≤ u := min'_le _ _ ((hm u).mpr hu)
      have h₂ : u ≤ b := le_max' _ _ ((hm u).mpr hu)
      omega
    intro hu
    by_cases h₁ : u = a
    · exact h₁.symm ▸ ha
    by_cases h₂ : u = b
    · exact h₂.symm ▸ hb
    exact r.convex a b u ha hb (by omega) (by omega)
  exact ⟨0,0,fun u => iff_of_false (fun hu => he ⟨u,(hm u).mpr hu⟩) (by omega)⟩

open Filter Topology

theorem cost_limit (N : ℕ) : Tendsto (cost N) atTop (𝓝 0) := by
  have hh : Tendsto (fun y : ℝ => 6/y^99) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have he := hh.const_mul (N:ℝ)
  unfold cost
  simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
    (he.const_mul 240).add ((he.pow 2).const_mul 480)

theorem cost_small (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ξ → cost N (dilate t U) < ε :=
  eventually_dilate ((cost_limit N).eventually (gt_mem_nhds hε))

end Photo
end AH.Census.Group
