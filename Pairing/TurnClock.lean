module

public import Pairing.RoundGroup
public import Pairing.MotionControl
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Read the same word from the terminal endpoint by complementing the cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)
local notation "κ₀" => clash z₀ v δ

def opposite (d : B → ℕ) (b : B) := univ.sup d - d b

def mirror (δ : I → X) (y : X) (j : J) := y - z₀ j - dest δ (v j)

theorem opposite_inj (hd : Function.Injective d) : Function.Injective (opposite d) := by
  intro b c e
  have hb := le_sup (f := d) (mem_univ b)
  have hc := le_sup (f := d) (mem_univ c)
  unfold opposite at e
  apply hd
  omega

theorem opposite_cut (h : S ∈ cuts d) : Sᶜ ∈ cuts (opposite d) := by
  obtain ⟨k,rfl⟩ := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,univ.sup d + 1 - k,?_⟩
  ext b
  have hb := le_sup (f := d) (mem_univ b)
  rw [mem_compl,show b ∈ before d k ↔ d b < k from
    ⟨fun t => (mem_filter.mp t).2,fun t => mem_filter.mpr ⟨mem_univ _,t⟩⟩]
  constructor
  · intro he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp only [opposite]
    omega
  intro he
  have he' : univ.sup d - d b < univ.sup d + 1 - k := (mem_filter.mp he).2
  omega

omit [Fintype I] in
theorem opposite_walk (δ : I → X) (S : Finset B) (w : Word B I) :
    walked δ S w + walked δ Sᶜ w = dest δ w := sum_add_sum_compl _ _

omit [Fintype I] [Fintype J] in
theorem opposite_clash (hy : dest δ w = y) (h : κ₀ S (walked δ S w)) :
    clash (mirror z₀ v δ y) v δ Sᶜ (walked δ Sᶜ w) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  rw [mirror,← hy,← opposite_walk δ S w,← opposite_walk δ S (v j),← hj]
  abel

def watch (d : B → ℕ) (u : B → ℝ) (a : ℝ) :=
  (cuts d).filter fun S => a ≤ elapsed u S ∧ elapsed u S ≤ (∑ b, u b)/2

def evades (δ : I → X) (d : B → ℕ) (w : Word B I) :=
  ∀ S ∈ cuts d, ¬clash z₀ v δ S (walked δ S w)

def misses (δ : I → X) (d : B → ℕ) (u : B → ℝ) (w : Word B I) :=
  ∀ S ∈ cuts d, elapsed u S ≤ (∑ b, u b)/2 → ¬clash z₀ v δ S (walked δ S w)

omit [Fintype I] [Fintype J] in
theorem evades_of_halves (hy : dest δ w = y)
    (hf : misses z₀ v δ d u w) (hb : misses (mirror z₀ v δ y) v δ (opposite d) u w) :
    evades z₀ v δ d w := by
  intro S hS h
  by_cases ht : elapsed u S ≤ Θ/2
  · exact hf S hS ht h
  apply hb Sᶜ (opposite_cut hS) _ (opposite_clash z₀ v hy h)
  have he : elapsed u S + elapsed u Sᶜ = Θ := sum_add_sum_compl _ _
  linarith only [he,ht]

end AH.Census.Group.Heat.Motion
