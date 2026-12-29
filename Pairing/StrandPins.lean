module

public import Pairing.Strand
public import Pairing.Toggle
public import Pairing.Rewire

/-! # Pin values at the two terminal tiles and the erased hops -/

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

include w

omit [AddCommGroup X] in
theorem first (j : κ) : A (l j) = .quiet (d₁ j) true := by
  obtain ⟨a,ha⟩ := (w.early j).2
  simp [firstSpan,ha,Placed.upper]

omit [AddCommGroup X] in
theorem last (j : κ) : A (r j) = .quiet (s₁ j) true := by
  obtain ⟨a,ha⟩ := (w.late j).2
  simp [lastSpan,ha,Placed.lower]

include g

theorem endpoints (j : κ) :
    (s₁ j).BoundedBy ℛ₂ false true ∧ (d₁ j).BoundedBy ℛ₂ true false := by
  have hv := g.valid (r j)
  have hv' := g.valid (l j)
  have h₁ := w.entry_mark g (r j)
  have h₂ := exit_mark (E := E) (r := r) g (r j)
  have h₃ := w.entry_mark g (l j)
  have h₄ := exit_mark (E := E) (r := r) g (l j)
  have hl : r j ∉ Set.range l := by rintro ⟨k,hk⟩; exact w.apart k j hk
  have hr : l j ∉ Set.range r := by rintro ⟨k,hk⟩; exact w.apart j k hk.symm
  have ha := h₁.mpr ⟨(w.late j).1,hl⟩
  have hb : ¬W (A (r j)).leaves := fun h => (h₂.mp h).2 ⟨j,rfl⟩
  have hc : ¬W (A (l j)).enters := fun h => (h₃.mp h).2 ⟨j,rfl⟩
  have hd := h₄.mpr ⟨(w.early j).1,hr⟩
  rw [w.last] at hv ha hb
  rw [w.first] at hv' hc hd
  change (s₁ j).BoundedBy ℛ true true at hv
  change (d₁ j).BoundedBy ℛ true true at hv'
  change W (s₁ j).left at ha
  change ¬ W (s₁ j).right at hb
  change ¬ W (d₁ j).left at hc
  change W (d₁ j).right at hd
  constructor
  · simpa only [ha,hb,ite_true,ite_false,Bool.not_true] using toggle_span W T hv
  simpa only [hc,hd,ite_true,ite_false,Bool.not_true] using toggle_span W T hv'

theorem transit {i : σ} {a b : Strip X I N} (hi : A i = .move a b) :
    a.BoundedBy ℛ₂ false (if i ∈ E then false else true) ∧
    b.BoundedBy ℛ₂ (if i ∈ E then false else true) false := by
  have hv := g.valid i
  rw [hi] at hv
  have ha : ¬W a.left := w.skip g hv.1.first
  have hb : ¬W b.right := w.skip g hv.2.1.last
  have hd : i ∉ Set.range l := by
    rintro ⟨j,rfl⟩
    rw [w.first] at hi
    contradiction
  have hs : i ∉ Set.range r := by
    rintro ⟨j,rfl⟩
    rw [w.last] at hi
    contradiction
  have hu := (w.entry_mark g i).trans (and_iff_left hd)
  have hv' := (exit_mark (E := E) (r := r) g i).trans (and_iff_left hs)
  rw [hi] at hu hv'
  change W b.left ↔ i ∈ E at hu
  change W a.right ↔ i ∈ E at hv'
  constructor
  · simpa only [ha,hv',ite_false,Bool.not_true] using toggle_span W T hv.1
  simpa only [hb,hu,ite_false,Bool.not_true] using toggle_span W T hv.2.1

theorem stationary {i : σ} {a : Strip X I N} {p : Bool} (hi : A i = .quiet a p)
    (hl : i ∉ Set.range l) (hr : i ∉ Set.range r) :
    a.BoundedBy ℛ₂ (if i ∈ E then !p else p) (if i ∈ E then !p else p) := by
  have hv := g.valid i
  have ha := (w.entry_mark g i).trans (and_iff_left hl)
  have hb := (exit_mark (E := E) (r := r) g i).trans (and_iff_left hr)
  rw [hi] at ha hb hv
  change W a.left ↔ i ∈ E at ha
  change W a.right ↔ i ∈ E at hb
  change a.BoundedBy ℛ p p at hv
  simpa only [ha,hb] using toggle_span W T hv

end AH.Wick.Clock.Strands
