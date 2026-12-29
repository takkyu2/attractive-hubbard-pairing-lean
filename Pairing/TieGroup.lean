module

public import Pairing.TiePrice
public import Pairing.TieIdle
public import Pairing.BlockCells
import Mathlib.Tactic.Ring

/-! # Integrating an entire layer of disjoint corrections -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable {J : Finset I}

def legal (J : Finset I) (T : Finset E) :=
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → K.apart i j) ∧ ∀ i ∈ J, K.ready i ⊆ T

def region (J : Finset I) := J.biUnion K.used

def frozen (J : Finset I) (T : Finset E) := T \ K.region J

omit [Fintype E] in
theorem all_in (hj : K.legal J T) : K.region J ⊆ T := by
  intro e he
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  exact hj.2 i hi (K.inside i h)

omit [Fintype E] in
theorem clear (hj : K.legal J T) (i : I) (hi : i ∈ J) (j : I) (hh : j ∈ J) (h : i ≠ j) :
    Disjoint (K.used i) (K.used j) :=
  Disjoint.mono_left (K.inside i) (K.separate i j (hj.1 i hi j hh h))

def insideWeight (t : E → ℤ) (J : Finset I) (T : Finset E) (x : E → Off) :=
  (∏ i ∈ J, K.sample G t i x) * ∏ e ∈ K.frozen J T, G.still e (x e)

theorem in_sum (ht : t ∈ base G.n) (hj : K.legal J T) :
    Pays G.baseline (K.insideWeight G t J T) (∏ i ∈ J, (K.system G t).amount i) := by
  have hp := Pays.combine G.law J (K.sample G t) (K.system G t).amount K.used
    (fun i _ => K.pays G ht i) (fun i _ => K.local_sample G i t) (K.clear hj)
  have hq := Pays.cells G.law (K.frozen J T) G.still (fun _ => 1)
    (fun e _ => G.still_pays e)
  rw [prod_const_one] at hq
  rw [← mul_one (∏ i ∈ J, _)]
  refine Pays.join (S := K.region J) G.law hp hq ?_ (Reads.cells _ G.still) ?_
  · exact fun x y h => prod_congr rfl fun i hi => K.local_sample G i t x y
      (fun e he => h e (mem_biUnion.mpr ⟨i,hi,he⟩))
  exact disjoint_left.mpr fun _ he h => (mem_sdiff.mp h).2 he

omit [Fintype E] in
theorem in_reads (hj : K.legal J T) : Reads T (K.insideWeight G t J T) := by
  intro x y h
  unfold insideWeight
  have hh : ∀ e ∈ K.region J, x e = y e := fun e he => h e (K.all_in hj he)
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => K.local_sample G i t x y
      (fun e he => hh e (mem_biUnion.mpr ⟨i,hi,he⟩)))
    (Reads.cells _ G.still x y fun e he => h e (mem_sdiff.mp he).1)

end Kit
end AH.Tie
