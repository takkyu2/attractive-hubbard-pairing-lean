module

public import Pairing.PinSwitch
import Mathlib.Tactic.Linarith

/-! # The two ends of a visible move change in opposite directions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Wire

variable {n : ℕ} {J C X I : Type} [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C}
  {b : Bin n} {R : Tape n J} {k h : ℕ} {a : Arc X I} {u v : Bits J}
  {j : J} {l r : ℕ} {p : Bool}

namespace Passage

variable (hp : Passage e δ F c b R k a u v) (hr : room F c b R k h)
  (hj : F j = c)
include hp hj

theorem left_end (he : e j = dst δ a) (hd : dst δ a ≠ src δ a) :
    u j = true ∧ v j = false := by
  have hs := hp.shift j hj
  rw [he,Wire.pin,Wire.pin,ite_eq_left rfl,ite_eq_right hd.symm] at hs
  cases he₁ : u j <;> cases he₂ : v j <;> norm_num [he₁,he₂,bit] at hs
  simp

theorem right_end (he : e j = src δ a) (hd : dst δ a ≠ src δ a) :
    u j = false ∧ v j = true := by
  have hs := hp.shift j hj
  rw [he,Wire.pin,Wire.pin,ite_eq_right hd,ite_eq_left rfl] at hs
  cases he₁ : u j <;> cases he₂ : v j <;> norm_num [he₁,he₂,bit] at hs
  simp

include hr

theorem describe (hx : Switch b R j p l r) :
    l < k ∧ k+h < r ∧ p = u j ∧ (!p) = v j :=
  surrounds hx (hr j hj).2.2 (hp.follow j hj)

theorem detect (hx : Switch b R j p l r) :
    e j = dst δ a ∧ p = true ∨ e j = src δ a ∧ p = false := by
  obtain ⟨_,_,h₁,h₂⟩ := hp.describe hr hj hx
  have hs := hp.shift j hj
  rw [← h₁,← h₂,Wire.pin,Wire.pin] at hs
  cases p
  · right
    refine ⟨?_,rfl⟩
    by_contra he
    rw [ite_eq_right (Ne.symm he)] at hs
    split at hs <;> norm_num [bit] at hs
  left
  refine ⟨?_,rfl⟩
  by_contra he
  rw [ite_eq_right (Ne.symm he)] at hs
  split at hs <;> norm_num [bit] at hs

theorem realize (hv : v j = !u j) : ∃ l r, Switch b R j (u j) l r := by
  obtain ⟨hl,hu,he⟩ := hr j hj
  obtain ⟨l,r,p,q,hp',hq,h₁,h₂,hg⟩ := ends hl hu he
  have h₃ := hp.follow j hj _ _ hp'
  have h₄ := hp.follow j hj _ _ hq
  rw [ite_eq_left h₁] at h₃
  rw [ite_eq_right (by omega),hv] at h₄
  exact ⟨l,r,h₃ ▸ hp',h₄ ▸ hq,by omega,hg⟩

theorem unique (hx : Switch b R j p l r)
    {p' : Bool} {l' r' : ℕ} (hx' : Switch b R j p' l' r') :
    l = l' ∧ r = r' ∧ p = p' := by
  obtain ⟨h₁,h₂,_⟩ := hp.describe hr hj hx
  obtain ⟨h₃,h₄,_⟩ := hp.describe hr hj hx'
  exact same_interval hx hx' h₁ (by omega) h₃ (by omega)

end Passage

def interior (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (j : J) :=
  F j = c ∧ ∀ a, touches δ (e j) a →
    (∃ i, F i = c ∧ e i = dst δ a) ∧ ∃ i, F i = c ∧ e i = src δ a

end AH.Census.Group
