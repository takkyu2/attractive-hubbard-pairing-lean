module

public import Pairing.EndsNet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common long links cancel exactly in the cutoff commutator -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ ι τ : Type} {C D E F : Ends σ} {M N : SqR σ}
  {r c : ι → σ} {r' c' : τ → σ} {χ : σ → ℝ}
open Patch

variable (h : Tied C D r c χ)
include h

theorem Tied.wall_eq (M N : SqR σ) (s : ℝ) :
    wall (C.put M s) (D.put N s) χ = wall M N χ := by
  ext i j
  rw [wall,wall,Matrix.of_apply,Matrix.of_apply,apply_port h.before,apply_port h.after]
  by_cases he : C.port i j ∨ D.port i j
  · rw [← h.aligned _ _ he]
    by_cases hz : χ i = 0
    · simp only [hz,zero_mul,mul_zero]
    rw [h.common i j hz]
    ring
  rw [ite_eq_right (fun e => he (.inl e)),ite_eq_right (fun e => he (.inr e)),add_zero,add_zero]

theorem Tied.swap (hr : Set.range r = Set.range r') (hc : Set.range c = Set.range c') :
    Tied D C r' c' χ :=
  ⟨h.after,h.before,fun i j he => by rw [← hr,← hc]; exact h.closed i j he.symm,
    fun i j he => h.aligned i j he.symm,fun i j hz => (h.common _ _ hz).symm⟩

theorem Tied.incoming {i j : σ} (hi : i ∉ Set.range r) (hj : j ∈ Set.range c)
    (M : SqR σ) (s : ℝ) : C.put M s i j = M i j :=
  unchanged (fun he => hi ((h.closed _ _ (.inl he)).mpr hj)) M s

theorem Tied.outgoing {i j : σ} (hi : i ∈ Set.range r) (hj : j ∉ Set.range c)
    (M : SqR σ) (s : ℝ) : C.put M s i j = M i j :=
  unchanged (fun he => hj ((h.closed _ _ (.inl he)).mp hi)) M s

theorem Tied.cover (hc : Cover M N r c r' c' χ)
    (hx : ∀ i, χ i = 0 → i ∈ Set.range r) (s : ℝ) :
    Cover (C.put M s) (D.put N s) r c r' c' χ := by
  have he (i j) (hi : i ∉ Set.range r) : C.put M s i j = D.put N s i j := by
    rw [apply_port h.before,apply_port h.after,h.common _ _ (fun hz => hi (hx i hz)),hc.rows _ hi]
  refine ⟨hc.ri,hc.ci,hc.ri',hc.ci',hc.rs,hc.cs,fun i hi j => he _ _ hi,?_,?_,?_⟩
  · intro j hj i
    by_cases hi : i ∈ Set.range r
    · rw [h.outgoing hi hj,(h.swap (r' := r) (c' := c) rfl rfl).outgoing hi hj,hc.cols _ hj]
    exact he _ _ hi
  · intro i hi j
    rw [h.incoming hi (show c' j ∈ Set.range c by rw [hc.cs]; exact ⟨_,rfl⟩)]
    exact hc.incoming i hi j
  intro j hj i
  rw [h.outgoing (show r i ∈ Set.range r from ⟨_,rfl⟩) hj]
  exact hc.outgoing j hj i

end Ends
end AH.Wick.Clock
