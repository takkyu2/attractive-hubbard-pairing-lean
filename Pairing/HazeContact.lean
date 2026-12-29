module

public import Pairing.VeilReturn
public import Pairing.FibreRoom
public import Pairing.FibreClashes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One simultaneous contact test per separated destination cell -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

def group (x : C) := univ.filter fun i => M.G i x

omit [Fintype C] in
theorem mem_group {x : C} {i : M.I} : i ∈ M.group x ↔ M.G i x := by simp [group]

structure Contact (M : Deck u v p η) (d : C → C → ℕ) (k : ℕ) (a : ℝ) where
  q : ℝ
  δ : ℝ
  c : ℝ
  saf : M.g.Safe M.P q
  nn : 0 ≤ δ
  low : δ ≤ 1/2
  width : ∀ i, (M.g.width i:ℝ)*q ≤ δ
  diag : ∀ i, M.a (i,i) ≤ c
  cost : ∀ x, ((M.group x).card:ℝ) * (2*Real.exp (2*c)*δ) ≤ a^(k+1)
  close : ∀ i j x y e, M.G i x → M.G j y → M.g.incident i e → M.g.incident j e →
    d x y ≤ 2*(k+1)

def knocked (r : M.Perm) (t : M.Table) (z : M.Flags) (k : ℕ) (s : Spot C) :=
  s.1 = k ∧ s.2 ∈ M.clash r (M.idx (line r (shut _)) t z)

theorem struck (r : M.Perm) (t : M.Table) (z : M.Flags) (s : Spot C)
    (h : M.knocked r t z k s) :
    ∃ i ∈ M.group s.2, M.g.pinned i t := by
  have he := h.2
  rw [M.no_spurious] at he
  obtain ⟨i,hi,hp⟩ := M.mem_hit.mp he
  exact ⟨i,M.mem_group.mpr (hi.2.2.symm ▸ hi.2.1),hp⟩

end Deck
end AH.Fibre
