module

public import Pairing.Curve
public import Pairing.Toggle

/-! # Recovering the erased pins from the geometric curves -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}
  {E : Finset σ} {l r : κ → σ}

variable {u : Fin (n+1)} {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}


def swept (u w : Fin (n+1)) (γ : κ → Fin (n+1) → X) (z : Grid n X) : Prop :=
  u < z.1 ∧ z.1 ≤ w ∧ ∃ i, γ i z.1 = z.2

namespace Paths

variable [Fintype κ] {γ : κ → Fin (n+1) → X} {w : Fin (n+1)}
  (p : Paths A u m v) (h : ∀ i a, follows (γ i) (A (v i a)))
  (hw : ∀ i, (A (finish v i)).enters.1 ≤ w ∧ w < (A (finish v i)).leaves.1)
local notation "W" => Strands.marks A (used v) (finish v)

include p h hw

theorem on_curve {z : Grid n X} (hz : W z) : swept u w γ z := by
  obtain ⟨j,hj,hn,rfl⟩ := hz
  obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hj
  exact ⟨p.after i a,(p.before i a hn).trans (hw i).1,i,(h i a).exit⟩

theorem recover (g : Tiled R L A) {z : Grid n X} {b : Bool}
    (hz : R z.1 = some (z.2,b)) : W z ↔ swept u w γ z := by
  refine ⟨p.on_curve h hw,?_⟩
  rintro ⟨h₁,h₂,i,he⟩
  obtain ⟨a,ha,hb⟩ := p.intervals i z.1 h₁ (h₂.trans (hw i).2.le)
  have hf := (h i a).pin (g.valid _) ha hb hz he
  refine ⟨_,uses i a,?_,hf⟩
  rintro ⟨j,hj⟩
  rw [← hj] at hf
  exact not_lt_of_ge h₂ ((hw j).2.trans_eq (congrArg Prod.fst hf))

omit h hw in
theorem sum_used (g : Tiled R L A) (f : σ → ℝ) :
    ∑ i ∈ used v, f i = ∑ j, ∑ a, f (v j a) := by
  rw [used,sum_image (p.slots g).injOn,Fintype.sum_sigma]
  rfl

end Paths
end AH.Wick.Clock

namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {κ : Type} [Fintype κ] {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}
  {u w : Stamp N (width X I)} {γ : κ → Stamp N (width X I) → X}

theorem recover_toggle (p : Paths A u m v) (h : ∀ i a, follows (γ i) (A (v i a)))
    (hw : ∀ i, (A (Paths.finish v i)).enters.1 ≤ w ∧ w < (A (Paths.finish v i)).leaves.1)
    (g : Tiled ℛ Λ A) :
    toggle (Strands.marks A (Paths.used v) (Paths.finish v)) T = toggle (swept u w γ) T := by
  funext i
  cases he : T i with
  | none => simp [toggle,he]
  | some q =>
    obtain ⟨x,b⟩ := q
    have he' : ℛ (pinSlot X I i) = some (x,b) := by rw [fine_slot,he]
    have he'' := p.recover h hw g (z := (pinSlot X I i,x)) he'
    rw [toggle_at _ _ he,toggle_at _ _ he,he'']

end AH.Sweep.Panel
