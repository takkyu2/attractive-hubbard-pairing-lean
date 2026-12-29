module

public import Pairing.RideExtract
public import Pairing.FieldTimes

/-! # Fixed output rows for all seed lists, with no change of the two physical cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel


variable {N k : ℕ} {X : Type} {a b : Fin N} {θ : ℝ}
  {T : Record X N}

def idleRows (V : ℕ) (a : Fin N) (T : Record X N) :=
  ∀ u : Fin N, a ≤ u → u.val ≤ a.val + 2*V → T u = none

def nearFaces (a b : Fin N) (z₁ z₂ : Fin k → Fin N) :=
  (∀ j, a ≤ z₁ j ∧ (z₁ j).val ≤ a.val + 2*k) ∧
  (∀ j, b ≤ z₂ j ∧ (z₂ j).val ≤ b.val + 2*k)

theorem nearFaces.spare_both {n : ℕ} {a b : Fin (side n)} {T : Record X (side n)}
    {z₁ z₂ : Fin k → Fin (side n)} {V : ℕ}
    (h : nearFaces a b z₁ z₂) (hk : k ≤ V)
    (ha : idleRows V a T) (hb : idleRows V b T) :
    (∀ j, spare T a (z₁ j)) ∧ (∀ j, spare T b (z₂ j)) := by
  constructor
  · intro j
    obtain ⟨hl,hr⟩ := h.1 j
    exact ⟨hl,fun z hz hz' => ha _ hz.le (by omega)⟩
  intro j
  obtain ⟨hl,hr⟩ := h.2 j
  exact ⟨hl,fun z hz hz' => hb _ hz.le (by omega)⟩

theorem fix_faces (he : b.val = a.val + 2*short θ N) (hl : b.val + 2*k ≤ N) :
    a.val ≤ long k 0 θ N ∧
    ∃ z₁ z₂ : Fin k → Fin N, faceSlots a.val (short θ N) z₁ z₂ ∧ nearFaces a b z₁ z₂ := by
  let z₁ (j : Fin k) : Fin N := ⟨a.val+j.val,by omega⟩
  let z₂ (j : Fin k) : Fin N := ⟨b.val+k+j.rev.val,by omega⟩
  refine ⟨by unfold long; omega,z₁,z₂,⟨fun _ => rfl,?_⟩,?_,?_⟩
  · intro j; dsimp [z₂]; omega
  · intro j; simp only [Fin.le_def,z₁]; omega
  intro j; simp only [Fin.le_def,z₂]; omega

end AH.Census.Group
