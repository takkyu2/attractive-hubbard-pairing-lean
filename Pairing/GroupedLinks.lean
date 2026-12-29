module

public import Pairing.LargeLinks
public import Pairing.Detached
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Adding one large link in every designated tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace


namespace ArrayCore

variable {X σ κ : Type} {n : ℕ} {L : SqR (Grid n X)}
  {R : Pins n X} {A : σ → Placed n X} {z : κ → σ} {u v : κ → Grid n X}

structure Vacancies (A : σ → Placed n X) (L : SqR (Grid n X)) (z : κ → σ)
    (u v : κ → Grid n X) : Prop where
  distinct : Function.Injective z
  gap : ∀ i, Detached A L (z i) (u i) (v i)

namespace Vacancies
variable (g : Vacancies A L z u v)
include g

theorem sources (i : κ) : ∃ k, (A (z i)).source L k = u i := by
  obtain ⟨s,d,h,⟨j,hj⟩,_⟩ := (g.gap i).opening
  rw [h]
  exact ⟨Sum.inl j,hj⟩

theorem rows (h : Tiled R L A) : Function.Injective u := by
  intro i j e
  obtain ⟨a,ha⟩ := g.sources i
  obtain ⟨b,hb⟩ := g.sources j
  have he : origin L A ⟨z i,a⟩ = origin L A ⟨z j,b⟩ := ha.trans (e.trans hb.symm)
  exact g.distinct (congrArg Sigma.fst (h.row_inj he))

variable [Fintype κ]

theorem primary (q : ℝ) : PrimaryChange A L (raisedLinks L u v q) := by
  intro a b hx
  obtain ⟨i,rfl,rfl⟩ := links_only hx
  obtain ⟨s,d,hz,ha,hb,_⟩ := (g.gap i).opening
  exact ⟨_,s,d,hz,ha,hb⟩

variable (h : Tiled R L A)
include h

omit [Fintype κ] in
theorem owner {s d : Span n X} {b : σ} (hb : A b = .move s d)
    {a : s.Idx} {i : κ} (hi : u i = s.pos a) : z i = b := by
  obtain ⟨j,hj⟩ := g.sources i
  have hx : ∃ k, (A b).source L k = s.pos a := by rw [hb]; exact ⟨Sum.inl a,rfl⟩
  obtain ⟨k,hk⟩ := hx
  have he : origin L A ⟨z i,j⟩ = origin L A ⟨b,k⟩ := hj.trans (hi.trans hk.symm)
  exact congrArg Sigma.fst (h.row_inj he)

theorem unaffected (q : ℝ) {b : σ} (hb : b ∉ Set.range z) :
    pieces (raisedLinks L u v q) A b = pieces L A b := by
  unfold pieces
  cases he : A b with
  | quiet s p => rfl
  | move s d =>
    apply congrArg (@Piece.move s.len d.len)
    ext i j
    exact links_out (fun l hl => hb ⟨l,g.owner h he hl⟩) ..

theorem at_gap (q : ℝ) (i : κ) {s d : Span n X} {a : s.Idx} {b : d.Idx}
    (hz : A (z i) = .move s d) (ha : s.pos a = u i) (hb : d.pos b = v i)
    (hn : L.submatrix s.pos d.pos = 0) :
    (raisedLinks L u v q).submatrix s.pos d.pos = needle a b q := by
  ext j k
  have he : L (s.pos j) (d.pos k) = 0 := congrArg (fun M => M j k) hn
  rw [Matrix.submatrix_apply,raisedLinks,Matrix.of_apply,he,zero_add,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [needle,Matrix.of_apply,← ha,← hb,s.pos_inj.eq_iff,d.pos_inj.eq_iff,eq_comm (a := j),
      eq_comm (a := k)]
  intro l _ hl
  exact ite_eq_right fun hx => hl (g.distinct (g.owner h hz hx.1))

variable {q r : ℝ}

theorem opened (hq : 1 ≤ q) (hr : 1 ≤ r) (i : κ) :
    Piece.regular r (pieces (raisedLinks L u v q) A (z i)) ∧
      (pieces (raisedLinks L u v q) A (z i)).volume = q := by
  obtain ⟨s,d,hz,⟨a,ha⟩,⟨b,hb⟩,hn⟩ := (g.gap i).opening
  have hv := g.at_gap h q i hz ha hb hn
  simp only [pieces,hz,Placed.tile,Piece.regular,Piece.volume,safeBack,hv,needle_overlap]
  exact ⟨⟨fun _ _ => by unfold needle; rw [Matrix.of_apply]; split <;> linarith,
    zero_lt_one.trans_le hq,Or.inr ⟨a,b,rfl⟩,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hq⟩,trivial⟩

theorem regular (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hc : ∀ b ∉ Set.range z, Piece.regular r (pieces L A b)) :
    ∀ b, Piece.regular r (pieces (raisedLinks L u v q) A b) := by
  intro b
  by_cases e : b ∈ Set.range z
  · obtain ⟨i,rfl⟩ := e
    exact (g.opened h hq hr i).1
  rw [g.unaffected h q e]
  exact hc b e

theorem opened_log [Fintype σ] (hq : 1 ≤ q) :
    ∑ b, Real.log (pieces (raisedLinks L u v q) A b).volume =
      Fintype.card κ * Real.log q +
        ∑ b ∈ univ.filter (fun a => a ∉ Set.range z), Real.log (pieces L A b).volume := by
  rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ Set.range z)]
  congr 1
  · have he : (univ.filter (fun a => a ∈ Set.range z)) = univ.image z := by ext; simp
    rw [he,sum_image g.distinct.injOn]
    simp only [(fun i => (g.opened h hq le_rfl i).2),sum_const,card_univ,nsmul_eq_mul]
  exact sum_congr rfl fun b hb => by rw [g.unaffected h q (mem_filter.mp hb).2]

end Vacancies
end ArrayCore
end AH.Wick.Clock
