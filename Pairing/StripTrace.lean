module

public import Pairing.StripWave
public import Pairing.Filtered
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extending two endpoint inequalities to the entire thermal circle -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T U A B C : SqR ι} {β r k m s : ℝ}

def twoTime (T : SqR ι) (β : ℝ) (B A : SqR ι) (s : ℝ) :=
  (thermal T (β-s) * B * thermal T s * A).trace / total T β

theorem twoTime_zero (T : SqR ι) (β : ℝ) (B A : SqR ι) :
    twoTime T β B A 0 = ev T β (B*A) := by
  rw [twoTime,ev_eq,sub_zero]
  simp [thermal,mul_assoc]

theorem twoTime_end (T : SqR ι) (β : ℝ) (B A : SqR ι) :
    twoTime T β B A β = ev T β (A*B) := by
  rw [twoTime,ev_eq,sub_self]
  simp only [thermal,neg_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  rw [trace_mul_cycle,trace_mul_cycle,mul_assoc]

def specPair (U B A : SqR ι) (i j : ι) := (Uᵀ*Bᵀ*U) j i * (Uᵀ*A*U) j i

theorem twoTime_form {E : ι → ℝ} (hu : Uᵀ*U = 1) (he : T = U * diagonal E * Uᵀ)
    (β s : ℝ) (B A : SqR ι) : twoTime T β B A s =
    (∑ i, ∑ j, weight (E i) (β-s)*weight (E j) s*specPair U B A i j) / total T β := by
  have h := mixed_form hu he hu he s (β-s) A Bᵀ
  rw [transpose_transpose] at h
  rw [twoTime,h]
  rfl

theorem filtered_form {E : ι → ℝ} (hu : Uᵀ*U = 1) (he : T = U * diagonal E * Uᵀ)
    (β s : ℝ) (B A : SqR ι) (f g : ι → ℝ) :
    mode E β (specPair U B A) s f g / total T β = twoTime T β (screen U B f g) A s := by
  rw [twoTime_form hu he,mode]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [specPair,specPair,screen_entries hu]
  ring

variable [Nonempty ι]

theorem guarded_strip (ht : T.IsSymm) (hβ : 0 < β) (hs : s ∈ Set.Icc (0:ℝ) β)
    (hb : Bound B r) (hr : 0 ≤ r) (hc : Bound (ad T B) k) (hk : 0 ≤ k)
    (h₀ : ∀ X, Guarded T β X r k → |ev T β (X*A)| ≤ m)
    (h₁ : ∀ X, Guarded T β X r k → |ev T β (X*Aᵀ)| ≤ m) :
    |twoTime T β B A s| ≤ 2*m := by
  obtain ⟨U,E,hu,he⟩ := split_real ht.eq
  have hz := total_pos ht.eq β
  rw [twoTime_form hu he,abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_assoc]
  apply strip_wave E β _ hβ hs
  intro u h f g hf hg
  rw [← div_le_iff₀ hz,← abs_of_pos hz,← abs_div,filtered_form hu he]
  rcases h with rfl|rfl
  · rw [twoTime_zero]
    exact h₀ _ (filtered_guard ht hu he hf hg hr hk hb hc)
  rw [twoTime_end,← ev_t ht,transpose_mul,screen_t]
  have hh := hc.transp.neg
  rw [ad_transpose _ ht.eq,neg_neg] at hh
  exact h₁ _ (filtered_guard ht hu he hg hf hr hk hb.transp hh)

end AH.GibbsTrace
