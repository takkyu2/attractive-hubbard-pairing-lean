module

public import Pairing.MistReach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining witness bounds with arbitrary dependence -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def twice (β : ℕ) := (β+1)+(β+1)

theorem Bound.trim {W : Ω → ℝ} (h : Bound μ E β S V c) (hw : ∀ o, 0 ≤ W o)
    (hv : ∀ o, W o ≤ V o) : Bound μ E β S W c :=
  ⟨hw,h.pos,fun Q hq hs => (μ.mono fun o =>
    mul_le_mul_of_nonneg_left (hv o) (event_nn E Q o)).trans (h.cap Q hq hs)⟩

theorem Bound.push (h : Bound μ E (twice β) S V (c^2)) (ha : S a) :
    Bound μ E (twice β) (fun b => S b ∧ distant a b) (fun o => bit (E o a)*V o)
      ((tax (β+1) a.1*c)^2) := by
  rw [mul_pow,pow_two,← tax_sum]
  exact h.more ha

theorem Bound.hold (h : Bound μ E β S V c) (p : Ω → Prop) (a : Request n) :
    Bound μ E β (fun b => S b ∧ distant a b) (fun o => bit (p o)*V o) c :=
  (h.down fun _ hb => hb.1).trim (fun _ => mul_nonneg (bit_nn _) (h.nn _))
    (fun _ => mul_le_of_le_one_left (h.nn _) (bit_le _))

theorem halve (β i : ℕ) : 2*tax (β+1) i ≤ tax β i := by
  rw [tax_sum,mul_left_comm]
  exact mul_le_of_le_one_right (tax_pos _ _).le
    ((mul_le_mul_of_nonneg_left (tax_anti 1 (Nat.zero_le i)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by norm_num [tax]))

theorem Bound.union_le {d : ℝ} (h : Bound μ E (twice β) S V (c^2))
    (h' : Bound μ E' (twice β) S V (d^2)) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : Q.Pairwise distant) (hs : ∀ a ∈ Q, S a) :
    μ (fun o => event (fun y a => E y a ∨ E' y a) Q o * V o) ≤ priceOf (tax β) Q*(c*d) := by
  let Y := fun y a => E y a ∨ E' y a
  induction Q generalizing S V c d with
  | nil =>
    simp only [event_nil,price_nil,one_mul]
    rcases le_total c d with hcd|hcd
    · exact h.total.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hcd hc)
    exact h'.total.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hcd hd)
  | cons a Q ih =>
    obtain ⟨ha,hq⟩ := List.pairwise_cons.mp hq
    obtain ⟨ha',hs⟩ := List.forall_mem_cons.mp hs
    have hh (b) (hb : b ∈ Q) := And.intro (hs b hb) (ha b hb)
    have ht := (tax_pos (β+1) a.1).le
    have h₁ := ih (h.push ha') (h'.hold (fun o => E o a) a) (mul_nonneg ht hc) hd hq hh
    have h₂ := ih (h.hold (fun o => E' o a) a) (h'.push ha') hc (mul_nonneg ht hd) hq hh
    apply le_trans _ ((add_le_add h₁ h₂).trans ?_)
    · rw [← μ.add]
      apply μ.mono
      intro o
      have hb : bit (E o a ∨ E' o a) ≤ bit (E o a) + bit (E' o a) := by
        by_cases he : E o a
        · rw [bit_true he,bit_true (Or.inl he)]; exact le_add_of_nonneg_right (bit_nn _)
        simp [he,bit]
      rw [event_cons]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
        (event_nn Y Q o)) (h.nn _)).trans_eq ?_
      dsimp [Y]
      ring
    rw [price_cons]
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (halve β a.1) (price_nn (tax_pos β) Q)) (mul_nonneg hc hd)
    linarith

theorem Thin.union {Y : Ω → Finset (Site n)}
    (h : Thin μ (twice β) X) (h' : Thin μ (twice β) Y) :
    Thin μ β (fun o => X o ∪ Y o) := by
  obtain ⟨E,k,hc,he⟩ := h
  obtain ⟨E',l,hc',he'⟩ := h'
  refine ⟨fun o a => E o a ∨ E' o a,max k l,⟨fun o a ha => ?_,fun o x hx => ?_⟩,?_⟩
  · exact ha.elim (fun he => (hc.bound o a he).trans_le (le_max_left ..))
      (fun he => (hc'.bound o a he).trans_le (le_max_right ..))
  · rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,hi⟩ := hc.covers _ _ hx
      exact ⟨i,.inl hi⟩
    obtain ⟨i,hi⟩ := hc'.covers _ _ hx
    exact ⟨i,.inr hi⟩
  intro Q hq
  have h₁ : Bound μ E (twice β) (fun _ => True) (fun _ => 1) (1^2) := by
    rw [one_pow]; exact he.bound _
  have h₂ : Bound μ E' (twice β) (fun _ => True) (fun _ => 1) (1^2) := by
    rw [one_pow]; exact he'.bound _
  simpa using h₁.union_le h₂ zero_le_one zero_le_one hq (fun _ _ => trivial)

end AH.Risk
