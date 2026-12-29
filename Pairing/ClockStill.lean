module

public import Pairing.ClockWatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # In a quiet bin all bits read at one site agree -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "B₀" => beforeBin A δ x w

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}
local notation "𝓞" => overlay F₀ layer Z₀

local notation "𝐖" => Watch T₀ A φ δ x w

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

def SameAt (T : Record X (side n)) (b : Bin n) (φ : Node X I (side n) → ℝ) (x : X) :=
  ∀ i q, i < b.len → T (b.stage i) = some (x,q) → ∀ l p, l < b.len →
    T (b.stage l) = some (x,p) → φ (pinSlot X I (b.stage i),x) = φ (pinSlot X I (b.stage l),x)

theorem Watch.still (h : 𝐖)
    (hs : Wire.pin (B₀ b) x₀ = Wire.pin (B₀ b + direction δ (w b)) x₀) :
    SameAt T₀ (A b) φ x₀ := by
  intro i _ hi _ l _ hl _
  have h₁ := h.either b i x₀ hi
  have h₂ := h.either b l x₀ hl
  simp only [hs,or_self] at h₁ h₂
  exact h₁.trans h₂.symm

theorem Watch.stays (h : 𝐖) (hs : w b ≠ none →
    x₀ ≠ B₀ b ∧ x₀ ≠ B₀ b + direction δ (w b)) : SameAt T₀ (A b) φ x₀ := by
  apply h.still
  by_cases he : w b = none
  · simp [he,direction]
  simp [Wire.pin,(hs he).1,(hs he).2]

omit [Fintype B] in
theorem SameAt.sum (h₀ : SameAt T₀ (A b) F₀ x₀)
    (h : ∀ i ∈ Z₀, SameAt T₀ (A b) (layer i) x₀) : SameAt T₀ (A b) 𝓞 x₀ := by
  intro i q hi hq l p hl hp
  rw [overlay,overlay,h₀ i q hi hq l p hl hp]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => h j hj i q hi hq l p hl hp)

omit [Nonempty J] [Fintype B] in
theorem same_at_stays (hb : (A b).indices ⊆ S) (hφ : Pulse.physical I T₀ φ)
    (hs : ∀ k, F k = c₀ → SameAt T₀ (A b) φ (j k)) :
    stays F c₀ (A b) (projected j S (paint I T₀ φ)) := by
  let W (k : J) (p : Bool) := ∃ i, (A b).marks (projected j S (paint I T₀ φ)) k i p
  refine ⟨fun k => decide (W k true),?_⟩
  intro k hk i p hp
  cases p
  · apply Eq.symm
    apply decide_eq_false
    rintro ⟨l,hl⟩
    have hp' := (projected_mark hb hp.1).mp hp
    have hl' := (projected_mark hb hl.1).mp hl
    obtain ⟨q,hq⟩ := (paint_clock (F₀ := φ) (I := I) _ _).mpr ⟨_,hp'⟩
    obtain ⟨p,hp''⟩ := (paint_clock (F₀ := φ) (I := I) _ _).mpr ⟨_,hl'⟩
    have he := (paint_pins hφ _ _ _ ((fine_some I _).mpr ⟨_,rfl,hp'⟩)).trans
      ((hs k hk i q hp.1 hq l p hl.1 hp'').trans
        (paint_pins hφ _ _ _ ((fine_some I _).mpr ⟨_,rfl,hl'⟩)).symm)
    exact Bool.false_ne_true (field_bit_eq he)
  exact (decide_eq_true (show W k true from ⟨i,hp⟩)).symm

end Passage
end AH.Census.Group.Heat.Motion
