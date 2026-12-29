module

public import Pairing.IslandPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Close a scalar inequality for the new boundary access -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable {D B E F : ℝ}

theorem absorb {V : SqR Ω} (hw : ∀ i j, 0 < W i j)
    (h₁ : F < 1) (hl : H + F*E ≤ E)
    (h : ∀ k : ℝ, 0 ≤ k → Controls V (k • W) → Controls V ((H + F*k) • W)) :
    Controls V (E • W) := by
  intro i j
  let p (z : Ω × Ω) := |V z.1 z.2| / W z.1 z.2
  obtain ⟨⟨u,v⟩,_,hm⟩ := exists_max_image univ p ⟨(i,j),mem_univ _⟩
  let k := p (u,v)
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) (hw _ _).le
  have ht : Controls V (k • W) := fun x y => (div_le_iff₀ (hw x y)).mp (hm (x,y) (mem_univ _))
  have hs : k ≤ H + F*k := (div_le_iff₀ (hw u v)).mpr (h k hk ht u v)
  have hh : k ≤ E := by
    by_contra! hn
    have hu := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hn)
    linarith only [hu,hs,hl]
  exact (ht i j).trans (mul_le_mul_of_nonneg_right hh (hw _ _).le)

def feedback (a B C H : ℝ) := a*(B*C) + a*(H*C*C)

theorem reaction_affine (a B C D H E : ℝ) :
    reaction a B C D H E = reaction a B C D H 0 + feedback a B C H * E := by
  unfold reaction feedback
  ring

end AH.Wick.Patch
