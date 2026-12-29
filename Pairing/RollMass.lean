module

public import Pairing.RollLocal
import Mathlib.Tactic.Positivity

/-! # Exact expansion of the full endpoint density, including both types of reads -/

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

def tiltFactor (V : (I → A) → (I → Ω) → Finset I → ℝ) (l : I → A) (f : I → Ω) :=
  G.factor l f * Real.exp (V l f univ - V l f ∅)
def hidden (o : I → ℕ) (d : I → I → ℕ) (t : I → A → Ω) (z : I × I → Bool) (i : I) :=
  G.pinned i t ∨ frozen o d z i
def piece (o : I → ℕ) (d : I → I → ℕ) (a : I × I → ℝ)
    (V : (I → A) → (I → Ω) → Finset I → ℝ) (l : I → A)
    (t : I → A → Ω) (z : I × I → Bool) :=
  G.score l t * prize o d a (V l (take l t)) z

omit [Fintype A] [Fintype Ω] in
theorem piece_eq {l' : I → A} (h : localTo V)
    (hs : ∀ j, G.hidden o d t z j → l j = l' j) :
    G.piece o d a V l t z = G.piece o d a V l' t z := by
  exact congrArg₂ (· * ·) (G.score_eq l t (fun _ hj => hs _ (.inl hj)))
    (same_cost l t h (fun _ hj => hs _ (.inr hj)))

variable (o d a V)
omit [Fintype A] [Fintype Ω] in
theorem pieces (ho : Injective o) (hd : ∀ i, Injective (d i)) (hc : G.controlled a V l) :
    ∑ z, G.piece o d a V l t z = G.tiltFactor V l (take l t) := by
  simp only [piece,← mul_sum,tiltFactor,show G.factor l (take l t) = G.score l t from rfl]
  by_cases hs : G.score l t = 0
  · rw [hs,zero_mul,zero_mul]
  rw [prizes o d a _ ho hd (hc _ hs)]

omit [Fintype A] [Fintype Ω] in
theorem piece_nn (hc : G.controlled a V l) (z : I × I → Bool) :
    0 ≤ G.piece o d a V l t z := by
  rw [piece]
  by_cases hs : G.score l t = 0
  · rw [hs,zero_mul]
  apply mul_nonneg (G.score_nn ..)
  apply prod_nonneg
  intro e _
  rw [bonus_eq]
  exact mul_nonneg (Real.exp_pos _).le ((dice o d a _ (hc _ hs)).nn e (z e))

theorem expand_all (ho : Injective o) (hd : ∀ i, Injective (d i))
    (hr : ∀ i, Dice (r i)) (hc : G.controlled a V l) :
    mean p₀ (G.tiltFactor V l) =
      ∑ t, ∑ z, law 𝓟 t * G.piece o d a V l t z := by
  rw [← look l hr,mean]
  exact sum_congr rfl fun u _ => by rw [← mul_sum,G.pieces l u o d a V ho hd hc]

end Graph
end AH.Roll
