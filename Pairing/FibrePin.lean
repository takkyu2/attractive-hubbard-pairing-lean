module

public import Pairing.FibreWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint table conflicts for demands that do not share a contact edge -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

variable (r : M.Perm)
local notation "ℓ" => (line r (shut M.I))
local notation "Ω₀" => (raw M.K (shut M.I) r)

theorem conflict {D : Type} (S : Finset D) (i : D → M.I)
    {q δ c : ℝ} (hs : M.g.Safe M.P q) (hp : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hw : ∀ b ∈ S, (M.g.width (i b):ℝ)*q ≤ δ)
    (hd : ∀ k ∈ S, ∀ b ∈ S, k ≠ b → ∀ e, M.g.incident (i b) e → ¬M.g.incident (i k) e)
    (ha : ∀ b ∈ S, M.a (i b,i b) ≤ c) :
    M.toll r (fun t _ => ∀ b ∈ S, M.g.pinned (i b) t) ≤
      M.norm r * (2 * Real.exp (2*c) * δ)^S.card := by
  rw [toll,event,norm,actual]
  by_cases hm : Ω₀ = 0
  · simp only [hm,zero_mul,le_refl]
  have hl := M.bound r _ (.inl rfl) hm
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (M.raw_nn ..)
  have he := M.g.conflicts ℓ i M.dice hs hp hδ hw hd M.reads hl ha
  rw [mul_comm] at he
  simp only [mean] at he
  simp only [price,← sum_mul,reading,fun t => M.g.pieces ℓ t M.o M.dist M.a M.V M.ord M.near hl,
    mean,mul_one]
  simpa only [Roll.test,bit,mul_ite,mul_one,mul_zero] using he

end Deck
end AH.Fibre
