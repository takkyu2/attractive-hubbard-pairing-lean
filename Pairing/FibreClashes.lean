module

public import Pairing.FibreWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Demanding at least one contact at each separated group of names -/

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

theorem clashes {B : Type} [Fintype B] (U : B → Finset M.I)
    {q δ c : ℝ} (hs : M.g.Safe M.P q) (hp : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hw : ∀ i, (M.g.width i:ℝ)*q ≤ δ)
    (hd : ∀ b b', b ≠ b' → ∀ i ∈ U b, ∀ j ∈ U b', ∀ e, M.g.incident i e → ¬M.g.incident j e)
    (ha : ∀ i, M.a (i,i) ≤ c) :
    M.toll r (fun t _ => ∀ b, ∃ i ∈ U b, M.g.pinned i t) ≤
      M.norm r * ∏ b, ((U b).card:ℝ) * (2 * Real.exp (2*c) * δ) := by
  simp only [← nsmul_eq_mul,← sum_const]
  refine M.witnesses r U (fun i t _ => M.g.pinned i t)
    (fun _ _ => 2 * Real.exp (2*c) * δ) ?_
  intro i
  simp only [prod_const]
  exact le_trans (M.sub r (B := fun t _ => ∀ b ∈ (univ : Finset B), M.g.pinned (i b) t)
    (fun _ _ hh b _ => hh b)) (M.conflict r univ (fun b => i b) hs hp hδ
      (fun _ _ => hw _) (fun b _ k _ hk =>
        hd k b (Ne.symm hk) _ (i k).property _ (i b).property) (fun _ _ => ha _))

end Deck
end AH.Fibre
