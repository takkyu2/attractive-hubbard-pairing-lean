module

public import Pairing.MistLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restricting a test and adding a new disjoint witness -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

theorem Joint.bound (h : Joint μ E β) (S : Request n → Prop) :
    Bound μ E β S (fun _ => 1) 1 := by
  refine ⟨fun _ => zero_le_one,zero_le_one,fun Q hq _ => ?_⟩
  simpa using h Q hq

theorem Bound.down (h : Bound μ E β S V c) (ht : ∀ a, T a → S a) :
    Bound μ E β T V c :=
  ⟨h.nn,h.pos,fun Q hq hh => h.cap Q hq (fun _ ha => ht _ (hh _ ha))⟩

theorem Bound.single (h : Bound μ E β S V c) (ha : S a) :
    μ (fun o => bit (E o a) * V o) ≤ tax β a.1 * c := by
  simpa using h.cap [a] (List.pairwise_singleton ..) (by simpa using ha)

theorem Bound.total (h : Bound μ E β S V c) : μ V ≤ c := by
  simpa using h.cap [] (by simp) (by simp)

theorem Bound.more (h : Bound μ E β S V c) (ha : S a) :
    Bound μ E β (fun b => S b ∧ distant a b) (fun o => bit (E o a)*V o) (tax β a.1*c) := by
  refine ⟨fun o => mul_nonneg (bit_nn _) (h.nn o),mul_nonneg (tax_pos ..).le h.pos,?_⟩
  intro Q hq ht
  have hh := h.cap (a::Q) (List.pairwise_cons.mpr ⟨fun _ hb => (ht _ hb).2,hq⟩)
    (List.forall_mem_cons.mpr ⟨ha,fun _ hb => (ht _ hb).1⟩)
  simpa only [event_cons,price_cons,mul_assoc,mul_comm,mul_left_comm] using hh

theorem Local.cost {H : Ω → Prop} {d : ℝ} (h : Local μ E β x r H d) (he : Joint μ E β) :
    μ (fun o => bit (H o)) ≤ d := by
  simpa using h _ _ (he.bound _)

theorem Local.weaken {H H' : Ω → Prop} {d d' : ℝ} (h : Local μ E β x r H d)
    (hh : ∀ o, H' o → H o) (hd : d ≤ d') : Local μ E β x r H' d' := by
  intro V c hb
  exact (μ.mono (fun o => mul_le_mul_of_nonneg_right (bit_mono (hh o)) (hb.nn o))).trans
    ((h _ _ hb).trans (mul_le_mul_of_nonneg_right hd hb.pos))

end AH.Risk
