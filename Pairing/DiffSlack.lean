module

public import Pairing.DiffTrail
import Mathlib.Tactic.Linarith

/-! # Minimizing total excess in the integer difference constraints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Potential
open Function


variable {X E : Type} {x y z : X} {a : E} {S T : Finset E}
  {d : E → ℤ} {f : X → ℤ} {P : X → Prop}

namespace Graph
variable {H : Graph X E} {Q : E → Prop} {g : X → ℤ}

def slack (H : Graph X E) (d : E → ℤ) (f : X → ℤ) (a : E) :=
  f (H.src a) - f (H.dst a) - d a

def tight (H : Graph X E) (d : E → ℤ) (f : X → ℤ) (a : E) :=
  0 ≤ H.slack d f a

def pinned (P : X → Prop) (g f : X → ℤ) := ∀ x, P x → f x = g x
def fits (H : Graph X E) (d : E → ℤ) (f : X → ℤ) :=
  ∀ a, f (H.src a) - f (H.dst a) ≤ d a

variable [Fintype E]

def excess (H : Graph X E) (d : E → ℤ) (f : X → ℤ) :=
  ∑ e, (H.slack d f e).toNat

structure Best (H : Graph X E) (d : E → ℤ) (P : X → Prop) (g f : X → ℤ) : Prop where
  fixed : pinned P g f
  minimal : ∀ p, pinned P g p → H.excess d f ≤ H.excess d p

theorem best (H : Graph X E) (d : E → ℤ) (P : X → Prop) (g : X → ℤ) :
    ∃ f, H.Best d P g f := by
  have h : ∃ k, ∃ f, pinned P g f ∧ H.excess d f = k :=
    ⟨_,g,fun _ _ => rfl,rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec h
  exact ⟨f,hf,fun p hp => he.trans_le (Nat.find_min' h ⟨p,hp,rfl⟩)⟩

theorem Best.move (h : H.Best d P g f) (ha : 0 < H.slack d f a)
    (p : X → ℤ) (hp : ∀ x, P x → p x = 0)
    (hu : ∀ b, p (H.src b) ≤ p (H.dst b) + 1)
    (ht : ∀ b, H.tight d f b → p (H.src b) ≤ p (H.dst b))
    (he : p (H.src a) < p (H.dst a)) : False := by
  have h₀ := h.minimal (f+p) (fun x hx => by rw [Pi.add_apply,hp x hx,add_zero,h.fixed x hx])
  apply h₀.not_gt
  unfold excess
  refine sum_lt_sum ?_ ⟨a,mem_univ _,?_⟩
  · intro b _
    have h₁ := ht b
    have h₂ := hu b
    unfold tight slack at h₁
    simp only [slack,Pi.add_apply]
    omega
  unfold slack at ha
  simp only [slack,Pi.add_apply]
  omega

end Graph
end AH.Potential
