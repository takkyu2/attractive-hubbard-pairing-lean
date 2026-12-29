module

public import Pairing.StrandPins
public import Pairing.RewireSum

/-! # Reassembly after toggling the occupied pins traversed by the selected paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Strands
open GibbsTrace ArrayCore Sweep Sweep.Panel Records

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {κ : Type} {E : Finset σ} {l r : κ → σ}
local notation "W" => marks A E r
local notation "s₁" => lastSpan A r
local notation "d₁" => firstSpan A l
local notation "T₂" => toggle W T
local notation "ℛ₂" => finePins I T₂

variable (w : Strands A E l r) (g : Tiled (finePins I T) (lines δ t U μ β T) A)

variable [Fintype σ]

def retained (A : σ → Placed (Depth N (width X I)) X) (E : Finset σ) :=
  univ.filter fun i => i ∉ E ∧ ∃ a b, A i = .move a b

local notation "V" => retained (I := I) (N := N) A E
include w g

theorem assembled : Rewire A ℛ₂ V s₁ d₁ := by
  refine ⟨?_,fun j => ⟨⟨_,w.last j⟩,⟨_,w.first j⟩⟩,?_,?_,w.endpoints g,?_⟩
  · intro i hi
    obtain ⟨hn,a,b,he⟩ := (mem_filter.mp hi).2
    obtain ⟨ha,hb⟩ := w.transit g he
    rw [ite_eq_right hn] at ha hb
    exact ⟨a,b,he,by rw [he]; exact ⟨ha,hb,ha.apart hb⟩⟩
  · intro i j he
    apply w.finish
    exact g.unique_leg (s := s₁ j) (by rw [w.last]; exact he.symm) (by rw [w.last]; rfl)
  · intro i j he
    apply w.start
    exact g.unique_leg (s := d₁ j) (by rw [w.first]; exact he.symm) (by rw [w.first]; rfl)
  intro i hi x hx
  cases he : A i with
  | quiet a p =>
    rw [he] at hx
    change x = a at hx
    subst x
    by_cases hl : i ∈ Set.range l
    · obtain ⟨j,rfl⟩ := hl
      rw [w.first] at he
      exact .inr ⟨j,.inr (Placed.quiet.inj he).1.symm⟩
    by_cases hr : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hr
      rw [w.last] at he
      exact .inr ⟨j,.inl (Placed.quiet.inj he).1.symm⟩
    exact .inl ⟨_,w.stationary g he hl hr⟩
  | move a b =>
    have h : i ∈ E := of_not_not fun hn =>
      hi (mem_filter.mpr ⟨mem_univ _,hn,a,b,he⟩)
    obtain ⟨ha,hb⟩ := w.transit g he
    rw [ite_eq_left h] at ha hb
    rw [he] at hx
    change x = a ∨ x = b at hx
    rcases hx with rfl|rfl
    · exact .inl ⟨false,ha⟩
    exact .inl ⟨false,hb⟩

omit w g in
theorem erased_volume [DecidableEq σ] :
    ∑ i ∈ (univ.filter fun i => (pieces Λ A i).charged) \ V, Real.log (pieces Λ A i).volume =
      ∑ i ∈ E, Real.log (pieces Λ A i).volume := by
  have hh : (univ.filter fun i => (pieces Λ A i).charged) \ V =
      E.filter fun i => (pieces Λ A i).charged := by
    ext i
    simp only [mem_sdiff,retained,mem_filter,mem_univ,true_and]
    cases he : A i with
    | quiet a p => simp [pieces,he,Placed.tile,Piece.charged]
    | move a b => simp [pieces,he,Placed.tile,Piece.charged]
  rw [hh]
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  cases he : A i with
  | quiet a p => simp [pieces,he,Placed.tile,Piece.volume]
  | move a b => exact (hn (mem_filter.mpr ⟨hi,by rw [pieces,he]; rfl⟩)).elim

end AH.Wick.Clock.Strands
