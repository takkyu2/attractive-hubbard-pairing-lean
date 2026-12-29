module

public import Pairing.CubeCost
public import Pairing.CubeRate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Charging distinct marks once for all the sites they cover -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℝ} {Z : Ω → Finset I}
  {S : Finset I} {G : I → Finset (Cell n)}

def Grants (μ : Mean Ω) (Z : Ω → Finset I) (c : ℝ) (p : I → ℝ) :=
  ∀ S, μ (fun o => bit (S ⊆ Z o)) ≤ c*∏ i ∈ S, p i

def light (G : I → Finset (Cell n)) (q : ℝ) (p : I → ℝ) :=
  ∀ x, ∑ i ∈ univ.filter (fun i => x ∈ G i), p i / q^(G i).card ≤ 1

def test (Z : Ω → Finset I) (G : I → Finset (Cell n)) (D : Finset (Cell n))
    (S : Finset I) (o : Ω) := bit (S ⊆ Z o ∧ D ⊆ (Z o).biUnion G)

theorem test_drop (Z : Ω → Finset I) (hx : x ∈ D) (_hs : Disjoint D (S.biUnion G))
    (o : Ω) : test Z G D S o ≤
      ∑ i ∈ univ.filter (fun i => x ∈ G i), test Z G (D \ G i) (insert i S) o := by
  by_cases hh : S ⊆ Z o ∧ D ⊆ (Z o).biUnion G
  · obtain ⟨i,hi,he⟩ := mem_biUnion.mp (hh.2 hx)
    have hm : i ∈ univ.filter (fun i => x ∈ G i) := mem_filter.mpr ⟨mem_univ i,he⟩
    refine le_trans ?_ (single_le_sum (f := fun i => test Z G (D \ G i) (insert i S) o)
      (fun _ _ => bit_nn _) hm)
    exact (bit_le _).trans_eq (bit_true (show insert i S ⊆ Z o ∧ D \ G i ⊆ (Z o).biUnion G from
      ⟨insert_subset hi hh.1,sdiff_subset.trans hh.2⟩)).symm
  rw [test,bit_false hh]
  exact sum_nonneg fun _ _ => bit_nn _

omit [Fintype I] in
theorem grant_disjoint {i : I} (hs : Disjoint D (S.biUnion G)) :
    Disjoint (D \ G i) ((insert i S).biUnion G) := by
  refine disjoint_left.mpr fun x hx hm => ?_
  obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hm
  rcases mem_insert.mp hj with rfl|hj
  · exact (mem_sdiff.mp hx).2 hx'
  exact disjoint_left.mp hs (mem_sdiff.mp hx).1 (mem_biUnion.mpr ⟨_,hj,hx'⟩)

omit [Fintype I] in
theorem drop_cost (hq : 0 < q) (h₁ : q ≤ 1) (D P : Finset (Cell n)) :
    q^(D \ P).card ≤ q^D.card / q^P.card := by
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_of_le_one hq.le h₁
    card_le_card_sdiff_add_card

end AH.Cubic
