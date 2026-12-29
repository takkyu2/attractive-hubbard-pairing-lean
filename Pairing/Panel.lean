module

public import Pairing.TileCover

/-! # Coarse stage and gate labels recovered from a remaining pulse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

theorem label (i : E) :
    ∃ u l, T u = none ∧ gateSlot u l = i.val ∧
       origin Λ A (ys i) = (i.val,tail δ l) ∧ position Λ A (xs i) = (i.val,head δ l) ∧
       wt i = dt N * rate t (μ+U/2) β l := by
  obtain ⟨l,he,hf,hg,hw⟩ := entry_exact (nonzero i)
  rw [row_time] at he hg
  obtain ⟨u,hu,hl⟩ := (serviced I T).mp he
  exact ⟨u,l,hu,hl,Prod.ext (row_time i) hf,hg,(actual _ _ i).trans hw⟩

def stage (i : E) := (label i).choose
def gate (i : E) := (label i).choose_spec.choose

theorem decode (i : E) :
    T (stage i) = none ∧ gateSlot (stage i) (gate i) = i.val ∧
      origin Λ A (ys i) = (i.val,tail δ (gate i)) ∧
      position Λ A (xs i) = (i.val,head δ (gate i)) ∧
      wt i = dt N * rate t (μ+U/2) β (gate i) :=
  (label i).choose_spec.choose_spec

theorem stamp (i : E) : gateSlot (stage i) (gate i) = i.val := (decode i).2.1
theorem cost_eq (i : E) : wt i = dt N * rate t (μ+U/2) β (gate i) := (decode i).2.2.2.2

theorem belongs (h : Tiled ℛ Λ A) (i : E) :
    (A (ys i).1).covers (i.val,tail δ (gate i)) ∧
    (A (xs i).1).covers (i.val,head δ (gate i)) := by
  have hu := unmarked (timed δ t U μ β T) i
  exact ⟨(Placed.source_iff Λ (h.valid _) (v := (i.val,_)) hu).mpr
    ⟨(ys i).2,(decode i).2.2.1.symm⟩,
    (Placed.target_iff Λ (h.valid _) (v := (i.val,_)) hu).mpr
    ⟨(xs i).2,(decode i).2.2.2.1.symm⟩⟩

def foot (I : Type) [Fintype I] (T : Record X N)
    (D : Placed (Depth N (width X I)) X) : Finset (Fin N × X) :=
  univ.filter fun z => T z.1 = none ∧ ∃ l : Index X I, D.covers (gateSlot z.1 l,z.2)

theorem hits (h : Tiled ℛ Λ A) (i : E) :
    (stage i,tail δ (gate i)) ∈ foot I T (A (ys i).1) ∧
    (stage i,head δ (gate i)) ∈ foot I T (A (xs i).1) := by
  simp only [foot,mem_filter,mem_univ,true_and]
  have hh := belongs h i
  rw [← stamp i] at hh
  exact ⟨⟨(decode i).1,_,hh.1⟩,(decode i).1,_,hh.2⟩

end AH.Sweep.Panel
