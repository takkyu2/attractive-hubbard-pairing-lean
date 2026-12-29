module

public import Pairing.Panel
public import Pairing.GateCard

/-! # Physical size estimates for arbitrary sets of remaining pulses -/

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

theorem identified (i j : E) (hu : stage i = stage j) (hl : gate i = gate j) :
    i = j := by
  apply Subtype.ext
  rw [← stamp i,← stamp j,hu,hl]

def spread (I : Type) [Fintype I] (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (S : Finset σ) :=
  S.biUnion fun s => foot I T (A s)

theorem outputs (h : Tiled ℛ Λ A) (s : σ) :
    (portsAt P ys s).card ≤ (foot I T (A s)).card * (2 * Fintype.card I + 1) := by
  apply gate_count δ (tail δ) (.inr rfl) stage gate identified
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact (hits h i).1

variable [Fintype σ]

theorem size (h : Tiled ℛ Λ A) :
    Fintype.card E ≤ (spread I T A univ).card * (2 * Fintype.card I + 1) := by
  rw [← card_univ]
  apply gate_count δ (tail δ) (.inr rfl) stage gate identified
  exact fun i _ => mem_biUnion.mpr ⟨_,mem_univ _,(hits h i).1⟩

theorem touched (h : Tiled ℛ Λ A) :
    (univ \ calm Λ A).card ≤
      2 * ((spread I T A (univ.filter fun s => (P s).charged)).card *
        (2 * Fintype.card I + 1)) := by
  let S := univ.filter fun s => (P s).charged
  let f := fun z : E → Labels Λ A => univ.filter (fun i => (z i).1 ∈ S)
  have h₁ : (f ys).card ≤ (spread I T A S).card * (2 * Fintype.card I + 1) := by
    apply gate_count δ (tail δ) (.inr rfl) stage gate identified
    exact fun i hi => mem_biUnion.mpr ⟨_,(mem_filter.mp hi).2,(hits h i).1⟩
  have h₂ : (f xs).card ≤ (spread I T A S).card * (2 * Fintype.card I + 1) := by
    apply gate_count δ (head δ) (.inl rfl) stage gate identified
    exact fun i hi => mem_biUnion.mpr ⟨_,(mem_filter.mp hi).2,(hits h i).2⟩
  have hs : univ \ calm Λ A ⊆ f ys ∪ f xs := by
    intro i hi
    simp only [mem_sdiff,mem_univ,calm,mem_filter,true_and] at hi
    simp only [f,S,mem_union,mem_filter,mem_univ,true_and]
    cases ha : (P (xs i).1).charged <;> cases hb : (P (ys i).1).charged <;>
      simp_all only [not_true_eq_false,true_and,or_true,true_or]
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))

end AH.Sweep.Panel
