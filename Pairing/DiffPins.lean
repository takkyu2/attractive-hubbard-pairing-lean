module

public import Pairing.DiffSlack
import Mathlib.Tactic.Linarith

/-! # Alternatives for an infeasible inequality, including pinned boundary values -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Potential
open Function


variable {X E : Type} {x y z : X} {a : E} {S T : Finset E}
  {d : E → ℤ} {f : X → ℤ} {P : X → Prop}

namespace Graph
variable {H : Graph X E} {Q : E → Prop} {g : X → ℤ}

variable [Fintype E]

theorem Best.upstream (h : H.Best d P g f) (ha : 0 < H.slack d f a)
    (hn : ¬ H.reaches (H.tight d f) (H.dst a) (H.src a)) :
    ∃ x, P x ∧ H.reaches (H.tight d f) x (H.src a) := by
  by_contra! hh
  let R (x : X) := H.reaches (H.tight d f) x (H.src a)
  refine h.move ha (fun x => if R x then -1 else 0) (fun x hx => ite_eq_right (hh x hx))
    (fun b => ?_) (fun b hb => ?_) ?_
  · split_ifs <;> omega
  · by_cases he : R (H.dst b)
    · rw [ite_eq_left he,ite_eq_left (show R (H.src b) from reaches.more he hb)]
    rw [ite_eq_right he]
    split <;> omega
  rw [ite_eq_left (show R (H.src a) from reaches.refl _),
    ite_eq_right (show ¬R (H.dst a) from hn)]
  omega

theorem Best.downstream (h : H.Best d P g f) (ha : 0 < H.slack d f a)
    (hn : ¬ H.reaches (H.tight d f) (H.dst a) (H.src a)) :
    ∃ y, P y ∧ H.reaches (H.tight d f) (H.dst a) y := by
  by_contra! hh
  let R (x : X) := H.reaches (H.tight d f) (H.dst a) x
  refine h.move ha (fun x => if R x then 1 else 0) (fun x hx => ite_eq_right (hh x hx))
    (fun b => ?_) (fun b hb => ?_) ?_
  · split_ifs <;> omega
  · by_cases he : R (H.src b)
    · rw [ite_eq_left he,ite_eq_left (show R (H.dst b) from
        reaches.trans he (reaches.single hb))]
    rw [ite_eq_right he]
    split <;> omega
  rw [ite_eq_left (show R (H.dst a) from reaches.refl _),
    ite_eq_right (show ¬R (H.src a) from hn)]
  omega

omit [Fintype E] in
theorem Trail.tight_cost (ht : H.Trail (H.tight d f) y x S) :
    ∑ e ∈ S, d e ≤ f x - f y :=
  ht.cost (fun _ h' => sub_nonneg.mp h')

theorem fit_or_pins (H : Graph X E) (d : E → ℤ) (P : X → Prop) (g : X → ℤ)
    (hd : ∀ e, 0 ≤ d e) :
    (∃ f, pinned P g f ∧ H.fits d f) ∨
    ∃ f x y a S T, P x ∧ P y ∧ H.Trail (H.tight d f) (H.src a) x S ∧
      H.Trail (H.tight d f) y (H.dst a) T ∧
      (∑ e ∈ S, d e) + d a + (∑ e ∈ T, d e) < g x - g y := by
  obtain ⟨f,hf⟩ := H.best d P g
  by_cases h : H.fits d f
  · exact .inl ⟨f,hf.fixed,h⟩
  unfold fits at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have he : 0 < H.slack d f a := sub_pos.mpr ha
  have hn : ¬ H.reaches (H.tight d f) (H.dst a) (H.src a) := by
    rintro ⟨S,hS⟩
    linarith [hS.tight_cost,hd a,show 0 ≤ ∑ e ∈ S, d e from sum_nonneg fun e _ => hd e]
  obtain ⟨x,hx,S,hS⟩ := hf.upstream he hn
  obtain ⟨y,hy,T,hT⟩ := hf.downstream he hn
  exact .inr ⟨f,x,y,a,S,T,hx,hy,hS,hT,by
    rw [← hf.fixed x hx,← hf.fixed y hy]
    linarith [hS.tight_cost,hT.tight_cost]⟩

end Graph
end AH.Potential
