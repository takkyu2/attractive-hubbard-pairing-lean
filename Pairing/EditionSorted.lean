module

public import Pairing.EditionKeys

/-! # No multiplicity across physical keys in either sector -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}
local notation "𝑲" => (Edition.keys P key)
local notation "𝑱" => (↥𝑲)
variable [Fintype Ω]
namespace Edition
variable {D₀ : Edition C ↥(Edition.keys P key) Ω δ n t U μ β i₀}
    {j j' : ↥(Edition.keys P key)}
variable {mode : Option Bool}

namespace Sorted
variable (h : Edition.Sorted D₀)
include h

theorem identify (hc : D₀.coin j = D₀.coin j')
    (he : key j.val.1 mode T = j.val.2) (he' : key j'.val.1 mode T = j'.val.2) :
    j = j' := by
  rw [h.coin j,h.coin j'] at hc
  exact Subtype.ext (Prod.ext hc (he.symm.trans (by rw [hc,he'])))

theorem closed : D₀.singleClosed := by
  intro j j' r f r' f' ha ha' hc he
  have h₀ := (h.reads j).closed r f ha
  have h₁ := (h.reads j').closed r' f' ha'
  unfold Edition.closed at he
  rw [he] at h₀
  exact h.identify hc h₀ h₁

theorem opened : D₀.singleOpen := by
  intro z j j' i r f i' r' f' ha ha' hc he
  have h₀ := (h.reads j).opened z i r f ha
  have h₁ := (h.reads j').opened z i' r' f' ha'
  unfold Edition.opened at he
  rw [he] at h₀
  exact h.identify hc h₀ h₁

theorem kept_iff : D₀.kept x T ↔ (x,key x none T) ∈ 𝑲 := by
  constructor
  · rintro ⟨j,rfl,r,f,ha,rfl⟩
    rw [h.coin j,Edition.closed,(h.reads j).closed _ _ ha]
    exact j.property
  intro hm
  let j : 𝑱 := ⟨(x,key x none T),hm⟩
  exact ⟨j,h.coin j,(h.reads j).covers T rfl⟩

theorem retained (hx : P x T) : D₀.kept x T :=
  h.kept_iff.mpr (mem_keys.mpr ⟨T,hx,rfl⟩)

end Sorted
end Edition

end AH.Fibre.Lane
