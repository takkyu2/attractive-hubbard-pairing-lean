module

public import Pairing.RetainClocks

/-! # Enlargement preserves the original calibrated rates without any new bound -/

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
local notation "Φ₆" => (Prepared e δ F c S D T K L h t U β η)
local notation "Ψ₆" => (Prepared e' δ F' c' S D T K L h t U β η)
include r

variable {A : Finset (Coord n)}
local notation "Ψ₀" => (spareSlots e' δ F' c' D S T h A)

variable {l₁ l₂ l₃ l₄ : ℕ}

theorem lift_prepared (hp : Ψ₆) (hw : Ψ₀) (he : ∀ i ∈ A, Φ i = none) :
    Φ₆ := by
  refine ⟨r.lift_read hp.clean hw he,?_,hp.loss⟩
  intro b j k hj hk hn
  obtain ⟨j',hj',rfl⟩ := r.up j hj
  obtain ⟨k',hk',rfl⟩ := r.up k hk
  rw [r.jump_eq]
  exact hp.rates b _ _ hj' hk' (fun he => hn (congrArg r.ix he))

end Retain
end AH.Census.Group
