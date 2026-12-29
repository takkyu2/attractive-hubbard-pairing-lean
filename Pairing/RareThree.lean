module

public import Pairing.VeilUnion

/-! # Combining three observations of the same closed record -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open QXY.Ray

variable {C Ω : Type} [Fintype C] {μ : Mean Ω} {d : C → C → ℕ} {p : ℝ}
    {f g h : Ω → C → Prop}
local notation "𝔸₀" => (tighten (tighten p))

def flaggedSet (f : Ω → C → Prop) (T : Ω) := univ.filter (f T)

def tripleSet (f g h : Ω → C → Prop) := flaggedSet (fun T c => f T c ∨ g T c ∨ h T c)

theorem mem_flagged {T : Ω} {c : C} : c ∈ flaggedSet f T ↔ f T c := by
  simp [flaggedSet]

theorem triple_clear {T : Ω} {c : C} :
    c ∉ tripleSet f g h T ↔ ¬f T c ∧ ¬g T c ∧ ¬h T c := by
  simp [tripleSet,mem_flagged]

theorem Rare.three (hf : Rare μ d (flaggedSet f) 𝔸₀)
    (hg : Rare μ d (flaggedSet g) 𝔸₀) (hh : Rare μ d (flaggedSet h) 𝔸₀)
    (hp : 0 ≤ p) : Rare μ d (tripleSet f g h) p := by
  apply ((hf.union hf (sq_nonneg _)).union (hg.union hh (sq_nonneg _)) hp).down
  intro T c hc
  rw [tripleSet,mem_flagged] at hc
  simpa only [mem_union,mem_flagged,or_self] using hc

end AH.Veil
