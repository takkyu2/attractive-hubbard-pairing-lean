module

public import Pairing.Rewire

/-! # Exact accounting for retained, deleted and forced volumes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Rewire
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R R' : Pins n X} {L H : SqR (Grid n X)}
  {A : σ → Placed n X} {V : Finset σ} {s d : κ → Span n X}


local notation "C" => blocks A R' V s d
local notation "j₀" => index (κ := κ) A R' V

theorem regular {r : ℝ} (hp : ∀ i, Piece.regular r (pieces L A i)) :
    ∀ z ∉ Set.range j₀, Piece.regular r (pieces L C z) := by
  rintro (x|i|i) hn
  · trivial
  · exact hp _
  exact (hn ⟨i,rfl⟩).elim

variable [Fintype X] [Fintype κ]

theorem retained :
    ∑ z ∈ univ.filter (fun z => z ∉ Set.range j₀), Real.log (pieces L C z).volume =
      ∑ i ∈ V, Real.log (pieces L A i).volume := by
  rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hc (i : κ) : (Sum.inr (Sum.inr i) : Part A R' V κ) ∈ Set.range j₀ := ⟨i,rfl⟩
  have hn (i : ↥V) : (Sum.inr (Sum.inl i) : Part A R' V κ) ∉ Set.range j₀ := by
    rintro ⟨z,hz⟩
    simp [index] at hz
  simp only [hc,not_true_eq_false,ite_false,hn,not_false_eq_true,ite_true,
    pieces,blocks,Placed.tile,Piece.volume,Real.log_one,ite_self,sum_const_zero,zero_add,add_zero]
  exact sum_attach V (fun i => Real.log (pieces L A i).volume)

variable (g : Rewire A R' V s d)
include g

theorem count :
    (univ.filter fun i => (pieces L C i).charged).card = V.card + Fintype.card κ := by
  have hk (i : ↥V) : (pieces L C (.inr (.inl i))).charged = true := by
    obtain ⟨x,y,hi,_⟩ := g.kept _ i.property
    simp [pieces,blocks,hi,Placed.tile,Piece.charged]
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [hk,ite_true,sum_const,smul_eq_mul,card_univ,Fintype.card_coe,mul_one]
  simp [pieces,blocks,Placed.tile,Piece.charged]

variable [Fintype σ]
local notation "Ch" => (Finset.filter (fun i => Piece.charged (pieces L A i)) univ)

omit [Fintype X] [Fintype κ] in
theorem subset : V ⊆ Ch := by
  intro i hi
  obtain ⟨x,y,h,_⟩ := g.kept i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [pieces,h]
  rfl

theorem charged_le : (univ.filter fun i => (pieces L C i).charged).card ≤
    (Ch).card + Fintype.card κ := by
  rw [g.count]
  exact Nat.add_le_add_right (card_le_card g.subset) _

theorem price :
    ∑ i, Real.log (pieces L A i).volume -
      ∑ z ∈ univ.filter (fun z => z ∉ Set.range j₀), Real.log (pieces L C z).volume =
      ∑ i ∈ Ch \ V, Real.log (pieces L A i).volume := by
  rw [retained,sub_eq_iff_eq_add,Finset.sum_sdiff g.subset]
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have hm : ¬ (pieces L A i).charged = true := fun he => hn (mem_filter.mpr ⟨hi,he⟩)
  cases he : pieces L A i with
  | quiet a p => exact Real.log_one
  | move f => rw [he] at hm; exact (hm rfl).elim

end AH.Wick.Clock.Rewire
