module

public import Pairing.Duet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entrywise gluing of four determinants with disjoint interiors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι ι' τ τ' κ σ : Type}
  {r c : ι → σ} {r' c' : ι' → σ} {u z : τ → σ} {u' z' : τ' → σ}
  {v w : κ → σ} {M M₁ M₂ M₃ : SqR σ} {χ ψ : σ → ℝ}

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype ι'] [DecidableEq ι'] [Fintype τ'] [DecidableEq τ']
  [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def chamber (M : SqR σ) (r c : ι → σ) (v w : κ → σ)
    (h : (M.submatrix r c).det ≠ 0) : Satellite κ where
  idx := ι
  core := M.submatrix r c
  outgoing := M.submatrix r w
  incoming := M.submatrix v c
  regular := h

structure Detached (M : SqR σ) (r c : ι → σ) (u z : τ → σ) : Prop where
  rows : Apart r u
  cols : Apart c z
  forward : ∀ i j, M (r i) (z j) = 0
  reverse : ∀ i j, M (u i) (c j) = 0

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype ι'] [DecidableEq ι'] [Fintype τ'] [DecidableEq τ']
  [Fintype σ] [DecidableEq σ] in
theorem Detached.swap (h : Detached M r c u z)
    (hr : Set.range r = Set.range r') (hc : Set.range c = Set.range c')
    (hu : Set.range u = Set.range u') (hz : Set.range z = Set.range z') :
    Detached M r' c' u' z' := by
  refine ⟨h.rows.swap hr hu,h.cols.swap hc hz,?_,?_⟩
  · intro i j
    obtain ⟨a,ha⟩ := show r' i ∈ Set.range r by rw [hr]; exact ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := show z' j ∈ Set.range z by rw [hz]; exact ⟨_,rfl⟩
    rw [← ha,← hb,h.forward]
  intro i j
  obtain ⟨a,ha⟩ := show u' i ∈ Set.range u by rw [hu]; exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := show c' j ∈ Set.range c by rw [hc]; exact ⟨_,rfl⟩
  rw [← ha,← hb,h.reverse]

def localized (M M₁ : SqR σ) (r c : ι → σ) :=
  (∀ i, i ∉ Set.range r → ∀ j, M₁ i j = M i j) ∧
    (∀ j, j ∉ Set.range c → ∀ i, M₁ i j = M i j)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype σ] [DecidableEq σ] in
theorem Cover.focused (h : Cover M M₁ r c r' c' χ) : localized M M₁ r' c' :=
  ⟨fun i hi j => (h.rows i (h.rs.symm ▸ hi) j).symm,
    fun j hj i => (h.cols j (h.cs.symm ▸ hj) i).symm⟩

end AH.Wick.Patch
