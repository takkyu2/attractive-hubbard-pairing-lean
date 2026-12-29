module

public import Pairing.FiniteWalk
public import Pairing.SingleSlot

/-! # Successive free sweeps and their terminal identity rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock GibbsTrace Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N : ℕ} {R : Record X N}
  {v w : Fin N} {s : Stamp N (width X I)}

local notation "m" => width X I
local notation "τ" => tick m

def runBand (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] {N : ℕ}
    (j : Fin N) (s : Stamp N (width X I)) :=
  pinSlot X I j ≤ s ∧ s ≤ tick (width X I) j

local notation "B" => runBand X I

theorem band_tick (v : Fin N) : B v (τ v) := by
  refine ⟨le_of_lt (stamp_lt.mpr (.inr ⟨rfl,Fin.castSucc_lt_last _⟩)),le_rfl⟩

theorem band_gate (v : Fin N) (l : Index X I) : B v (gateSlot v l) := by
  refine ⟨?_,le_of_lt (stamp_lt.mpr (.inr ⟨rfl,Fin.castSucc_lt_last _⟩))⟩
  by_contra! h
  obtain hh|⟨_,hh⟩ := stamp_lt.mp h
  · exact lt_irrefl _ hh
  exact Nat.not_lt_zero _ hh

theorem band_disjoint (h : B v s) (g : B w s) : v = w := by
  rcases lt_trichotomy v w with e|e|e
  · exact ((not_lt.mpr (g.1.trans h.2)) (stamp_lt.mpr (.inl e))).elim
  · exact e
  exact ((not_lt.mpr (h.1.trans g.2)) (stamp_lt.mpr (.inl e))).elim

theorem band_none (hv : R v = none) (h : B v s) : finePins I R s = none := by
  rcases stamp_cases s with rfl|⟨u,k,rfl⟩
  · exact fine_zero ..
  have e : u = v := by
    rcases lt_trichotomy u v with e|e|e
    · exact ((not_lt.mpr h.1) (stamp_lt.mpr (.inl e))).elim
    · exact e
    exact ((not_lt.mpr h.2) (stamp_lt.mpr (.inl e))).elim
  subst u
  refine Fin.lastCases (fine_blank I R v) (fun j => ?_) k
  rw [fine_row,hv]
  simp

theorem band_short (v : Fin N) : Short (B v) (m+1) := by
  refine ⟨fun i j k hi hk hij hjk => ⟨hi.1.trans hij,hjk.trans hk.2⟩,?_⟩
  intro i k hi hk
  have h₁ := hi.1
  have h₂ := hk.2
  simp only [pinSlot,tick,clock,Fin.le_def,Fin.val_succ,finProdFinEquiv_apply_val,
    Fin.val_castSucc,Fin.val_last,start] at h₁ h₂
  omega

variable {p : Fin N}
def unionBand (p v : Fin N) (s : Stamp N (width X I)) :=
  tick (width X I) p ≤ s ∧ s ≤ tick (width X I) v

local notation "J" => unionBand (X := X) (I := I)

theorem tick_span (hp : p.val + 1 = v.val) :
    (τ p).val + (m+1) = (τ v).val ∧ (τ p).val + 1 = (pinSlot X I v).val := by
  simp only [pinSlot,tick,clock,Fin.val_succ,finProdFinEquiv_apply_val,
    Fin.val_castSucc,Fin.val_last,start,← hp,Nat.mul_add,Nat.mul_one]
  omega

theorem union_iff (hp : p.val + 1 = v.val) :
    J p v s ↔ s = τ p ∨ B v s := by
  have h := tick_span (X := X) (I := I) hp
  simp only [unionBand,runBand,Fin.le_def,Fin.ext_iff]
  omega

theorem union_short (hp : p.val + 1 = v.val) : Short (J p v) (m+1) := by
  refine ⟨fun i j k hi hk hij hjk => ⟨hi.1.trans hij,hjk.trans hk.2⟩,?_⟩
  intro i k hi hk
  have h₁ := hi.1
  have h₂ := hk.2
  have h₃ := (tick_span (X := X) (I := I) hp).1
  exact Nat.le_trans h₂ (h₃.symm.le.trans (Nat.add_le_add_right h₁ _))

end AH.Sweep
