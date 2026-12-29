module

public import Pairing.RollOne

/-! # One independent candidate trajectory for each possible destination of each name -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}
local notation "𝓣" => (I → A → Ω)
local notation "𝓟" => (fun i => law (r i))
local notation "p₀" => (fun i => r i (l i))

def take (l : I → A) (t : I → A → Ω) : I → Ω := fun i => t i (l i)

variable (h : ∀ i, Dice (r i))
include h

omit [Fintype I] in
theorem rows : Dice 𝓟 := ⟨fun i => (h i).nonneg,fun i => (h i).total⟩

omit [Fintype I] [Fintype A] in
theorem pick : Dice p₀ :=
  ⟨fun i => (h i).nn (l i),fun i => (h i).full (l i)⟩

omit [Fintype I] in
theorem piece (i : I) (a : A) (x : Ω) :
    ∑ w, (if w a = x then law (r i) w else 0) = r i a x := by
  simpa [mean] using (h i).at_one a (fun y => if y = x then 1 else 0)

variable (l)

theorem chances (f : I → Ω) :
    (∑ t : 𝓣, if take l t = f then law 𝓟 t else 0) = law p₀ f := by
  have he := Fintype.prod_sum (κ := fun _ : I => A → Ω)
    (fun i w => if w (l i) = f i then law (r i) w else 0)
  simp only [piece h] at he
  apply Eq.trans _ he.symm
  refine sum_congr rfl fun t _ => ?_
  split
  · rename_i h
    exact prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem look (W : (I → Ω) → ℝ) :
    mean 𝓟 (fun t => W (take l t)) = mean p₀ W := by
  rw [mean,mean]
  simp only [← chances l h, sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

end AH.Roll
