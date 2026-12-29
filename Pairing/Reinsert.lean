module

public import Pairing.PrimaryChange

/-! # The same residual expansion after adding arbitrary primary links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {L H : SqR (Grid n X)}
  {R : Pins n X} {A : σ → Placed n X}

namespace ArrayCore

variable [LinearOrder σ]

local notation "P" => pieces L A
local notation "Q" => pieces H A
local notation "ι" => recode L H A
local notation "xs" => x L A
local notation "ys" => y L A
local notation "xt" => ((recode L H A) ∘ x L A)
local notation "yt" => ((recode L H A) ∘ y L A)
local notation "wt" => w L A

theorem PrimaryChange.listed [Fintype σ] (g : PrimaryChange A L H)
    (h : Tiled R L A) (ht : Timed R L) :
    pulled H A (backbone R + H) = interior Q xt yt wt := by
  rw [(h.recoded H).total,interior]
  have hh : insertHops (basic Q) xt yt wt = interior Q xt yt wt := by
    unfold interior
    congr 1
  have he : insertHops (0 : SqR (Labels L A)) xs ys wt = 0 + remainder L A := by
    rw [← reinsert (h.single ht)]
    unfold x y w
    congr 1
  rw [zero_add] at he
  suffices basic Q + remainder H A = insertHops (basic Q) xt yt wt from this.trans hh
  rw [insertHops]
  congr 1
  ext u v
  obtain ⟨i,rfl⟩ := (ι).surjective u
  obtain ⟨j,rfl⟩ := (ι).surjective v
  rw [g.fixed h]
  refine (congrArg (fun B : SqR (Labels L A) => B i j) he.symm).trans ?_
  rw [insertHops,zero_add,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,gather,Matrix.of_apply,
    Function.comp_apply,Equiv.apply_eq_iff_eq]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

variable (L H A)

theorem same_impact : impacted Q xt = impacted P xs := by
  ext i
  simp only [impacted,mem_filter,mem_univ,true_and]
  exact Iff.of_eq (congrArg (fun b => b = true)
    (Placed.relabel_shortage L H (A (xs i).1) (xs i).2))

theorem same_boost : enhanced Q yt = enhanced P ys := by
  ext i
  simp only [enhanced,mem_filter,mem_univ,true_and]
  exact Iff.of_eq (congrArg (fun b => b = true)
    (Placed.relabel_excess L H (A (ys i).1) (ys i).2))

theorem same_drift [Fintype σ] :
    drift Q xt yt wt (calm L A) = drift P xs ys wt (calm L A) := by
  have he : (fun i => (Q i).full) = (fun i => (P i).full) :=
    funext fun i => Placed.relabel_full L H (A i)
  rw [drift,drift,he]
  rfl

variable {L H A} {r p : ℝ}

theorem recode_ordered [Fintype σ] (h : Tiled R L A) (ht : Timed R L)
    (hr : 1 ≤ r) (hp : 0 ≤ p) (hs : 2 * (r*p) ≤ 1)
    (hv : ∀ s, Piece.regular r (Q s))
    (hm : ∀ s, ∑ i ∈ portsAt P ys s, price P xs ys wt r i ≤ p) :
    Ordered Q xt yt wt (calm L A) r p := by
  refine ⟨hr,hp,hs,hv,fun i => ?_,fun i hi j _ => ?_,fun s => ?_⟩
  · exact (Placed.relabel_internal L H _ _).mpr (h.internal ht i)
  · exact recode_sync L H A _ _ (h.temporal ht i hi j)
  simp only [price,same_impact,same_boost]
  exact hm s

theorem PrimaryChange.estimate [Fintype σ] (g : PrimaryChange A L H)
    (h : Tiled R L A) (ht : Timed R L)
    (hr : 1 ≤ r) (hp : 0 ≤ p) (hs : 2 * (r*p) ≤ 1)
    (hv : ∀ s, Piece.regular r (Q s))
    (hm : ∀ s, ∑ i ∈ portsAt P ys s, price P xs ys wt r i ≤ p) :
    (pulled H A (backbone R + H)).det ≠ 0 ∧
    |Real.log (pulled H A (backbone R + H)).det - ∑ s, Real.log (Q s).volume -
      drift P xs ys wt (calm L A)| ≤
      2*r*removed (impacted P xs) (enhanced P ys) (calm L A) wt r +
        2*p^2 * ∑ j, |wt j| := by
  have he := ordered_log Q xt yt wt _ (recode_ordered h ht hr hp hs hv hm)
  rw [g.listed h ht]
  rw [same_impact,same_boost,same_drift] at he
  refine ⟨he.1,he.2.trans_eq ?_⟩
  congr 3

end ArrayCore
end AH.Wick.Clock
