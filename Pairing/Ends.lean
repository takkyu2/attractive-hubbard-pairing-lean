module

public import Pairing.LooseLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The value of a partial record depends on sets of endpoints only -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

structure Ends (σ : Type) where
  idx : Type
  [finite : Fintype idx]
  row : idx → σ
  col : idx → σ

attribute [instance] Ends.finite

namespace Ends

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {C D E F : Ends σ} {M M₁ M₂ M₃ : SqR σ} {x y ε : ℝ}

def count (C : Ends σ) := Fintype.card C.idx
def value (C : Ends σ) (M : SqR σ) := (force M C.row C.col).det^2
def put (C : Ends σ) (M : SqR σ) (s : ℝ) := raisedLinks M C.row C.col s
def amount (C : Ends σ) (M : SqR σ) (s : ℝ) := cutLog M C.row C.col s
def valid (C : Ends σ) (M : SqR σ) := Function.Injective C.row ∧ (force M C.row C.col).det ≠ 0

theorem admitted (h : C.valid M) : 0 < C.value M := sq_pos_of_ne_zero h.2

omit [Fintype σ] [DecidableEq σ] in
theorem relabel {ι τ : Type} {u : ι → σ} {v : τ → σ}
    (hu : Function.Injective u) (hv : Function.Injective v) (he : Set.range u = Set.range v) :
    ∃ e : ι ≃ τ, ∀ i, u i = v (e i) := by
  let z : Set.range u ≃ Set.range v :=
    ⟨fun i => ⟨i.val,he ▸ i.property⟩,fun i => ⟨i.val,he.symm ▸ i.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e := ((Equiv.ofInjective u hu).trans (z)).trans (Equiv.ofInjective v hv).symm
  refine ⟨e,fun i => ?_⟩
  exact (congrArg Subtype.val ((Equiv.ofInjective v hv).apply_symm_apply
    (z (Equiv.ofInjective u hu i)))).symm

theorem pairs (M : SqR σ)
    (hc : Function.Injective C.row) (hd : Function.Injective D.row)
    (hc' : Function.Injective C.col) (hd' : Function.Injective D.col)
    (he : Set.range C.row = Set.range D.row) (hf : Set.range C.col = Set.range D.col) :
    C.value M = D.value M := by
  obtain ⟨e,h⟩ := relabel hc' hd' hf
  exact force_reorder M hc hd he e h

theorem eventually_regular (h : C.valid M) :
    ∀ᶠ s in atTop, (C.put M s).det ≠ 0 := by
  have ht := (scaled_limit M h.1 C.col).eventually (eventually_ne_nhds h.2)
  filter_upwards [ht] with s hs
  exact right_ne_zero_of_mul hs

theorem limit (h : C.valid M) :
    Tendsto (fun s => 2 * C.amount M s) atTop (𝓝 (Real.log (C.value M))) := by
  rw [value,Patch.log_sq]
  exact (cut_limit h.1 h.2 (eventually_regular h)).const_mul 2

theorem amount_eq (C : Ends σ) (M : SqR σ) (s : ℝ) :
    2*C.amount M s = Real.log ((C.put M s).det^2) - 2*C.count*Real.log s := by
  rw [Patch.log_sq,amount,cutLog,put,count]
  ring

end Ends
end AH.Wick.Clock
