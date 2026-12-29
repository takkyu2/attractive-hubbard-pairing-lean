module

public import Pairing.HeatWindows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Keeping an arbitrary two-sided test at a fixed occupied seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I A B C M N : Type} [AddCommGroup X] {δ : I → X}
  {l : ℕ} {D : B → Bin l} {τ : ℝ} [Fintype I] [Fintype B]
  [Fintype M] [Fintype N] [Fintype A] [Fintype C]
  (e : Windows M N A C B) {u : B → ℝ} {q σ : ℝ}

local notation "w₀" => (0 : I → ℝ)
local notation "Ω" => Word M I → Word N I → ℝ
local notation "u₁" => (u ∘ e.first)
local notation "u₂" => (u ∘ e.second)
local notation "u₃" => (u ∘ e.early)
local notation "u₄" => (u ∘ e.late)

def seeded (δ : I → X) (x z : X) (F : Ω) (s : Word B I) :=
  if x + dest δ (s ∘ e.early) + dest δ (s ∘ e.first) = z
  then F (s ∘ e.first) (s ∘ e.second) else 0

omit [Fintype I] [Fintype B] [Fintype N] [Fintype C] in
theorem seeded_nn (x z : X) {F : Ω} (hf : ∀ m n, 0 ≤ F m n) (s : Word B I) :
    0 ≤ seeded e δ x z F s := by unfold seeded; split; exact hf ..; exact le_rfl

theorem seed_entry (x z y : X) (F : Ω)
    (m : Word M I) (n : Word N I) (a : Word A I) (c : Word C I) :
    let s := e.stitch I ((m,n),(a,c))
    (if afterAll δ x s = y then seeded e δ x z F s else 0) * run u w₀ s =
      F m n * (run u₁ w₀ m * run u₂ w₀ n) *
        ((if dest δ a = z-x-dest δ m then run u₃ w₀ a else 0) *
        (if dest δ c = y-z-dest δ n then run u₄ w₀ c else 0)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e.stitch_words m n a c
  dsimp only
  rw [show afterAll δ x (e.stitch I ((m,n),(a,c))) =
      x + dest δ (e.stitch I ((m,n),(a,c))) from rfl,e.four_dest,seeded,e.four_run,
      h₁,h₂,h₃,h₄]
  have he : x + dest δ a + dest δ m = z ↔ dest δ a = z-x-dest δ m := by
    rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
    abel_nf
  rw [he]
  by_cases h : dest δ a = z-x-dest δ m
  · have h' : x+((dest δ m+dest δ n)+(dest δ a+dest δ c)) = y ↔
        dest δ c = y-z-dest δ n := by
      rw [h,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
      abel_nf
    rw [h']
    rw [ite_eq_left h,ite_eq_left h]
    split <;> ring
  simp [h]

theorem seed_ends (x z y : X) (F : Ω) :
    bridgeWord D δ τ x y (seeded e δ x z F) =
      ∑ m, ∑ n, F m n *
        (run (ticks D τ ∘ e.first) w₀ m * run (ticks D τ ∘ e.second) w₀ n) *
        (kernel δ (ticks D τ ∘ e.early) w₀ (z-x-dest δ m) *
         kernel δ (ticks D τ ∘ e.late) w₀ (y-z-dest δ n)) := by
  rw [bridgeWord,e.sum_split]
  simp only [word_as_run,seed_entry]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  rw [kernel,kernel,Finset.sum_mul]
  simp only [Finset.mul_sum]

end AH.Census.Group.Heat
