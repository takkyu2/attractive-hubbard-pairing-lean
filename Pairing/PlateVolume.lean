module

public import Pairing.PlateSparse

/-! # Bounding every used link population before drawing the list -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

def room (L : Plan u v p η J) (M : ℝ) :=
  ∀ j e, ((univ.filter fun i => L.G j i (u e) ∨ L.G j i (v e)).card : ℝ) ≤ M

omit [Fintype J] in
theorem priced {j : L.Key} (hf : L.book.fee j ≠ 0) (i : L.I j.1) :
    L.P j.1 i (j.2 i) ≠ 0 := by
  intro he
  apply hf
  have hz : (∏ l, L.P j.1 l (j.2 l)) = 0 := prod_eq_zero (mem_univ i) he
  simp only [book,fee,fixedFee,hz,zero_mul,mul_zero]

omit [Fintype J] in
theorem room.capacity {M : ℝ} (hr : L.room M) {j : L.Key} (hf : L.book.fee j ≠ 0) (e : E) :
    (L.book.N j e:ℝ) ≤ M := by
  refine le_trans ?_ (hr j.1 e)
  change (Fintype.card { i // group j.2 i = some e }:ℝ) ≤ _
  rw [Fintype.card_subtype]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  have he := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hg := (L.terms j.1).active i _ (priced hf i)
  rw [edge_iff.mp he] at hg
  exact hg

end Plan
end AH.Label
