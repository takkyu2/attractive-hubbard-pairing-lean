module

public import Pairing.SourceLink
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Opening a directed tile whose two legs have no ordinary hop between them -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {L H : SqR (Grid n X)}
  {R : Pins n X} {A : σ → Placed n X}

namespace ArrayCore

structure Detached (A : σ → Placed n X) (L : SqR (Grid n X)) (z : σ)
    (u v : Grid n X) : Prop where
  opening : ∃ s d, A z = .move s d ∧ (∃ i, s.pos i = u) ∧ (∃ j, d.pos j = v) ∧
    L.submatrix s.pos d.pos = 0

variable {z : σ} {u v : Grid n X} {a r : ℝ} (g : Detached A L z u v)
include g

theorem Detached.primary (a : ℝ) : PrimaryChange A L (addLink L u v a) := by
  obtain ⟨s,d,he,h₁,h₂,_⟩ := g.opening
  exact inMove.link ⟨z,s,d,he,h₁,h₂⟩ _

theorem Detached.opened (ha : 0 < a) (hb : a ≤ 1) (hc : 1 ≤ r^2 * a) :
    Piece.regular r (pieces (addLink L u v a) A z) ∧
      (pieces (addLink L u v a) A z).volume = a := by
  obtain ⟨s,d,hz,⟨i,rfl⟩,⟨j,rfl⟩,he⟩ := g.opening
  have hh := overlap_link (L := L) i j a
  rw [he,show overlap (0 : Matrix s.Idx d.Idx ℝ) = 0 by simp [overlap],zero_add] at hh
  simp only [pieces,hz,Placed.tile,Piece.regular,safeBack,Piece.volume,hh]
  refine ⟨⟨fun k l => ?_,ha,Or.inl hb,hc⟩,trivial⟩
  have hv : L (s.pos k) (d.pos l) = 0 := congrArg (fun B => B k l) he
  simp only [Matrix.submatrix_apply,addLink,Matrix.of_apply,hv,zero_add]
  split <;> positivity

variable (h : Tiled R L A)
include h

theorem Detached.other {b : σ} (hn : b ≠ z) (a : ℝ) :
    pieces (addLink L u v a) A b = pieces L A b := by
  obtain ⟨s,d,hz,⟨i,rfl⟩,⟨j,rfl⟩,_⟩ := g.opening
  have hy : ∃ k, (A z).target L k = d.pos j := by
    rw [hz]
    exact ⟨Sum.inr j,rfl⟩
  obtain ⟨k,hk⟩ := hy
  have hv := h.disjoint b z hn
  unfold pieces
  cases he : A b with
  | quiet s p => rfl
  | move s' d' =>
    rw [he] at hv
    apply congrArg (@Piece.move s'.len d'.len)
    ext p q
    by_contra hc
    have hh := addLink_only (B := L) (a := a) (u := s.pos i) (v := d.pos j)
      (i := s'.pos p) (j := d'.pos q) hc
    exact hv (Sum.inr q) k (hh.2.trans hk.symm)

theorem Detached.regular (hs : ∀ b, b ≠ z → Piece.regular r (pieces L A b))
    (ha : 0 < a) (hb : a ≤ 1) (hc : 1 ≤ r^2 * a) :
    ∀ b, Piece.regular r (pieces (addLink L u v a) A b) := by
  intro b
  by_cases he : b = z
  · subst b
    exact (g.opened ha hb hc).1
  rw [g.other h he]
  exact hs b he

theorem Detached.log [Fintype σ] [DecidableEq σ] (ha : 0 < a) (hb : a ≤ 1) :
    ∑ s, Real.log (pieces (addLink L u v a) A s).volume =
      Real.log a + ∑ s ∈ univ.erase z, Real.log (pieces L A s).volume := by
  have he : 1 ≤ (1/a)^2 * a := by
    rw [one_div,inv_pow,← div_eq_inv_mul]
    exact (one_le_div (by positivity)).mpr (by nlinarith)
  rw [← add_sum_erase _ _ (mem_univ z),(g.opened ha hb he).2]
  congr 1
  exact sum_congr rfl fun b h' => by rw [g.other h (mem_erase.mp h').1]

end ArrayCore
end AH.Wick.Clock
