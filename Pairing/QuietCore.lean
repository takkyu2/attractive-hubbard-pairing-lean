module

public import Pairing.StrandEdit

/-! # Static tiles unaffected by erasure and the complete list of surviving full tiles -/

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
local notation "V" => retained (I := I) (N := N) A E
local notation "C" => Rewire.blocks A ℛ₂ V s₁ d₁

include w g

theorem untouched {i : σ} (hi : i ∉ E) : A i ∈ Set.range C := by
  cases he : A i with
  | quiet a p =>
    have hl : i ∉ Set.range l := by rintro ⟨j,rfl⟩; exact hi (w.early _).1
    have hr : i ∉ Set.range r := by rintro ⟨j,rfl⟩; exact hi (w.late _).1
    have hv := w.stationary g he hl hr
    rw [ite_eq_right hi] at hv
    exact ⟨.inl ⟨(a,p),⟨i,by rw [he]; rfl⟩,hv⟩,rfl⟩
  | move a b =>
    have hv : i ∈ V := mem_filter.mpr ⟨mem_univ _,hi,a,b,he⟩
    exact ⟨.inr (.inl ⟨i,hv⟩),he⟩

omit w g [Fintype σ] in
private theorem no_full {a : Strip X I N} {p q : Bool}
    (h : a.BoundedBy ℛ₂ true true) (h' : a.BoundedBy ℛ₂ p q) :
    p = true ∧ q = true :=
  (h'.collision h (i := 0) (j := 0) rfl).2

omit [Fintype σ] in
theorem full_before {a : Strip X I N} (ha : carried A a)
    (hv : a.BoundedBy ℛ₂ true true) : ∃ i, i ∉ E ∧ A i = .quiet a true := by
  obtain ⟨i,hi⟩ := ha
  cases he : A i with
  | quiet b p =>
    rw [he] at hi
    change a = b at hi
    subst b
    have hl : i ∉ Set.range l := by
      rintro ⟨j,rfl⟩
      rw [w.first] at he
      obtain ⟨rfl,rfl⟩ := Placed.quiet.inj he
      exact Bool.false_ne_true (no_full hv (w.endpoints g j).2).2
    have hr : i ∉ Set.range r := by
      rintro ⟨j,rfl⟩
      rw [w.last] at he
      obtain ⟨rfl,rfl⟩ := Placed.quiet.inj he
      exact Bool.false_ne_true (no_full hv (w.endpoints g j).1).1
    have hp := (no_full hv (w.stationary g he hl hr)).1
    have hn : i ∉ E := by
      intro hs
      have hh := w.live i hs
      rw [he] at hh
      change p = true at hh
      simp [hs,hh] at hp
    rw [ite_eq_right hn] at hp
    exact ⟨i,hn,by rw [he,hp]⟩
  | move b c =>
    rw [he] at hi
    have ht := w.transit g he
    change a = b ∨ a = c at hi
    rcases hi with rfl|rfl
    · exact (Bool.false_ne_true (no_full hv ht.1).1).elim
    exact (Bool.false_ne_true (no_full hv ht.2).2).elim

theorem remaining {a : Strip X I N} (ha : Placed.quiet a true ∈ Set.range C) :
    ∃ i, i ∉ E ∧ A i = .quiet a true := by
  obtain ⟨j,hj⟩ := ha
  have hv := (w.assembled g).valid j
  rw [hj] at hv
  exact w.full_before g (((w.assembled g).same a).mpr ⟨j,by rw [hj]; rfl⟩) hv

end AH.Wick.Clock.Strands
