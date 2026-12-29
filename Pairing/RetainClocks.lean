module

public import Pairing.RetainReserve
public import Pairing.JumpProb

/-! # The two-site probabilities and live amplitudes are invariant under padding -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}
local notation "Φ" => projected e S T
local notation "Ψ" => projected e' S T

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}

variable {a : Arc X I} {u w : Bits J'}
include r

variable {A : Finset (Coord n)}

variable {l₁ l₂ l₃ l₄ : ℕ}
local notation "φ₁" => (r.ix j)
local notation "φ₂" => (r.ix k)
local notation "φ₃" => (choices b Φ φ₁ φ₂ h)
local notation "φ₄" => (choices b Ψ j k h)
local notation "φ₅" => (lengthAt b Φ φ₁ φ₂)
local notation "φ₆" => (lengthAt b Ψ j k)
local notation "φ₇" => (liveAmplitude T b Φ φ₁ φ₂ t β)
local notation "φ₈" => (liveAmplitude T b Ψ j k t β)

omit [AddCommGroup X]

theorem rings_eq : ringsAt b Φ φ₁ = ringsAt b Ψ j := by
  funext i
  simp only [ringsAt,r.marks]

theorem interval_iff : Interval b Φ φ₁ l₁ l₂ ↔ Interval b Ψ j l₁ l₂ := by
  constructor
  · intro h
    refine ⟨?_,?_,h.lt,?_⟩ <;> rw [← r.rings_eq]
    · exact h.left
    · exact h.right
    exact h.empty
  intro h
  refine ⟨?_,?_,h.lt,?_⟩ <;> rw [r.rings_eq]
  · exact h.left
  · exact h.right
  exact h.empty

theorem window_iff : Window b Φ φ₁ φ₂ l₁ l₂ l₃ l₄ ↔ Window b Ψ j k l₁ l₂ l₃ l₄ :=
  ⟨fun h => ⟨r.interval_iff.mp h.a,r.interval_iff.mp h.d,h.pos⟩,
    fun h => ⟨r.interval_iff.mpr h.a,r.interval_iff.mpr h.d,h.pos⟩⟩

theorem choices_eq : φ₃ = φ₄ := by
  ext i
  simp only [choice_iff,available,r.window_iff]

theorem duration_eq : φ₅ = φ₆ := by
  funext i
  have hh : pairRing b Φ φ₁ φ₂ = pairRing b Ψ j k := by
    funext l
    simp only [pairRing,r.rings_eq]
  rw [lengthAt,lengthAt,hh]

theorem jump_eq : jumpMass b Φ φ₁ φ₂ h t β = jumpMass b Ψ j k h t β := by
  simp only [jumpMass,amplitude,r.choices_eq,r.duration_eq]

theorem live_eq : φ₇ = φ₈ := by
  funext i
  simp only [liveAmplitude,stages,r.duration_eq]

theorem select_eq : chooseTime T b Φ φ₁ φ₂ t β h = chooseTime T b Ψ j k t β h := by
  funext i
  simp only [chooseTime,liveMass,r.choices_eq,r.live_eq]

end Retain
end AH.Census.Group
