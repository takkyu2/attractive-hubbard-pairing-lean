module

public import Pairing.MistLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closure under arbitrary connected sets with a prescribed minimum density -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

theorem make_trip (hc : Cover X E k) (hp : Park.rich m (X o) P) (hm : m ≤ 41) (hx : x ∈ P) :
    ∃ j ≤ index k (Fintype.card (Site n)), promoted E o (j,x) := by
  obtain ⟨i,hi,hs⟩ := pick_layer hc hp hm
  obtain ⟨A,ha,hd,he⟩ := packing i (layer E o P i)
  have h₁ := (hs.trans (Nat.mul_le_mul_left _ he)).trans (pack_width i A.card)
  have h₂ := card_pos.mpr hp.1.1
  have h₃ : 0 < A.card := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at h₁; omega)
  let j := index i A.card
  have h₄ := index_le i h₃
  have h₅ : A ⊆ P := ha.trans (filter_subset ..)
  have h₆ : ∀ z ∈ A, fits x (2^j) (i,z) := by
    intro z hz
    exact (Nat.add_le_add_right ((hp.1.diameter hx (h₅ hz)).le.trans h₁) _).trans (index_size i h₃)
  have h₇ := tour (hp.1.walk hx) h₅ hd h₆ (fun z hz => (mem_filter.mp (ha hz)).2)
  refine ⟨j,?_,i,mem_range.mpr (Nat.lt_succ_of_lt h₄.1),
    A.card,mem_range.mpr (Nat.lt_succ_iff.mpr h₄.2),h₃,rfl,h₇.move ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ (mem_range.mp hi).le)
      (card_le_univ _))
  rw [dist_self,zero_add]
  exact Nat.mul_le_mul_left _ h₁

theorem Thin.cloud (h : Thin μ (reserveFor δ) X) (hm : m ≤ 41) :
    Thin μ δ (fun o => Park.cloud m (X o)) := by
  obtain ⟨E,k,hc,hj⟩ := h
  let N := index k (Fintype.card (Site n))
  let E' := fun o (a : Request n) => a.1 ≤ N ∧ promoted E o a
  refine ⟨E',N+1,⟨fun _ _ ha => Nat.lt_succ_iff.mpr ha.1,?_⟩,?_⟩
  · intro o x hx
    obtain ⟨_,P,hp,hh⟩ := mem_filter.mp hx
    obtain ⟨j,hj,he⟩ := make_trip hc hp hm hh
    exact ⟨j,hj,he⟩
  intro Q hq
  exact transfer (ρ := fun i => 2^i) hj (tax_pos δ)
    (fun a => (promoted_local μ E δ a).weaken (fun _ ha => ha.2) le_rfl) hq

end AH.Risk
