module

public import Pairing.RollCost
public import Pairing.RollBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The joint cost of pinning names on disjoint stars -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}
local notation "𝓟" => (fun i => law (r i))
local notation "p₀" => (fun i => r i (l i))

namespace Graph
variable (G : Graph I A Ω E) [Fintype E]
    (l) (i : I) (t : I → A → Ω) (x : A → Ω)
local notation "F₀" => G.score l
local notation "P₀" => G.pinned i

omit [Fintype I] in
theorem risk (hr : ∀ i, Dice (r i)) (h : G.Safe r q) :
    G.risky r i ((G.width i:ℝ)*q) := by
  intro t
  let S := univ.filter (G.incident i)
  let V (e : E) (p : A × A) (x : A → Ω) : ℝ :=
    if G.clashes (update t i x) e p then 1 else 0
  have hn (e p x) : 0 ≤ V e p x := by unfold V; split <;> norm_num
  have hv (x : A → Ω) :
      (if P₀ (update t i x) then (1:ℝ) else 0) ≤ ∑ e ∈ S, ∑ p ∈ G.menu e, V e p x := by
    split
    · rename_i hx
      obtain ⟨e,he,p,hp,h⟩ := hx
      apply le_trans _ (single_le_sum (f := fun e => ∑ p ∈ G.menu e, V e p x)
        (fun b _ => sum_nonneg fun a _ => hn ..) (show e ∈ S from mem_filter.mpr ⟨mem_univ _,he⟩))
      exact (le_of_eq (ite_eq_left h).symm).trans
        (single_le_sum (f := fun p => V e p x) (fun _ _ => hn ..) hp)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn ..
  apply ((hr i).mono hv).trans
  rw [mean]
  simp only [mul_sum]
  rw [sum_comm,width,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  exact (sum_le_sum (fun p hp => G.single i t hr h (mem_filter.mp he).2 hp)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem joint {C : Type} {J : Finset C} (a : C → I) (hr : ∀ i, Dice (r i))
    (h : G.Safe r q) {δ : ℝ} (hp : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hw : ∀ c ∈ J, (G.width (a c):ℝ)*q ≤ δ)
    (hs : ∀ c ∈ J, ∀ b ∈ J, c ≠ b → ∀ e, G.incident (a b) e → ¬G.incident (a c) e) :
    mean 𝓟 (test F₀ fun t => ∀ c ∈ J, G.pinned (a c) t) ≤
      (2*δ)^J.card * mean p₀ (G.factor l) := by
  rw [← look l hr]
  exact (rows hr).together a (fun c => G.pinned (a c)) (by positivity)
    (fun c hc u => G.rate l (a c) u hr
      (fun v => (G.risk (a c) hr h v).trans (hw c hc)) hp hδ)
    (fun c hc b hb hcb t x => G.independent (a c) t x (hs c hc b hb hcb))

end Graph
end AH.Roll
