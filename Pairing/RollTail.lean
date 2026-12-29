module

public import Pairing.RollMass
import Mathlib.Tactic.Positivity

/-! # Separated failures remain rare after both the contact and determinant reweightings -/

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

variable {o : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
  {V : (I → A) → (I → Ω) → Finset I → ℝ}
  {z : I × I → Bool} {c : ℝ}

local notation "U₁" => V l (take l t)

omit [Fintype A] [Fintype Ω] in
theorem reads (ho : Injective o) (hd : ∀ i, Injective (d i)) (hc : G.controlled a V l)
    (J : Finset (I × I)) :
    (∑ z : I × I → Bool, if ∀ e ∈ J, z e = true then G.piece o d a V l t z else 0) ≤
      G.tiltFactor V l (take l t) * ∏ e ∈ J, 2*a e := by
  by_cases hs : G.score l t = 0
  · simp only [piece,hs,tiltFactor,show G.factor l (take l t) = G.score l t from rfl,zero_mul,ite_self,sum_const_zero,le_refl]
  apply le_trans (b := G.tiltFactor V l (take l t) * (∑ z : I × I → Bool,
    if ∀ e ∈ J, z e = true then law (odds o d a U₁) z else 0)) _ (mul_le_mul_of_nonneg_left
    (tickets_joint o d a _ (hc _ hs) J)
    (mul_nonneg (G.score_nn l t) (Real.exp_pos _).le))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun y _ => by
    simp only [piece,tiltFactor,show G.factor l (take l t) = G.score l t from rfl,prize_eq o d a _ ho hd,mul_ite,mul_zero,mul_assoc])

theorem conflicts {C : Type} {J : Finset C} (j : C → I) (hr : ∀ i, Dice (r i))
    (h : G.Safe r q) {δ : ℝ} (hp : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hw : ∀ b ∈ J, (G.width (j b):ℝ)*q ≤ δ)
    (hs : ∀ k ∈ J, ∀ b ∈ J, k ≠ b → ∀ e, G.incident (j b) e → ¬G.incident (j k) e)
    (hl : localTo V) (hc : G.controlled a V l)
    (ha : ∀ b ∈ J, a (j b,j b) ≤ c) :
    mean 𝓟 (test (fun t => G.tiltFactor V l (take l t))
        fun t => ∀ b ∈ J, G.pinned (j b) t) ≤
      (2*Real.exp (2*c)*δ)^J.card * mean p₀ (G.tiltFactor V l) := by
  rw [← look l hr]
  exact (rows hr).together j (fun b => G.pinned (j b)) (by positivity)
    (fun b hb u => G.tilted_rate l (j b) u hr
      (fun v => (G.risk (j b) hr h v).trans (hw b hb)) hδ
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le)
      (G.compare l (j b) hl hc (ha b hb)))
    (fun c hc b hb hcb t x => G.independent (j c) t x (hs c hc b hb hcb))

end Graph
end AH.Roll
