module

public import Pairing.CountLaw
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing from simultaneous cell events to a fractional cover -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Cell

section
variable {Ω α : Type} [Fintype Ω] {S : Finset α} {p : Ω → ℝ} {g : α → Ω → ℝ}
  {d : α → ℝ}

def Admits (C : Finset α → Prop) (S : Finset α) (d : α → ℝ) : Prop :=
  ∀ v : α → ℝ, ∃ T ⊆ S, C T ∧ ∑ z ∈ S, d z * v z ≤ ∑ z ∈ T, v z

variable {C : Finset α → Prop}

theorem fractions (hp : ∀ i, 0 ≤ p i) (hd : Admits C S d)
    (h : ∀ T ⊆ S, C T → ∑ i, p i * Real.exp (∑ z ∈ T, g z i) ≤ 1) :
    ∑ i, p i * Real.exp (∑ z ∈ S, d z * g z i) ≤ 1 := by
  let x (i : Ω) := ∑ z ∈ S, d z * g z i
  let q (i : Ω) := p i * Real.exp (x i)
  let v (z : α) := ∑ i, q i * g z i
  obtain ⟨T,hT,ht,hle⟩ := hd v
  have hv : ∑ i, q i * x i ≤ ∑ i, q i * ∑ z ∈ T, g z i := by
    simp only [x,Finset.mul_sum,← mul_left_comm (d _) (q _)]
    rw [sum_comm,sum_comm (s := univ) (t := T)]
    simp only [← Finset.mul_sum]
    change (∑ z ∈ S, d z * v z) ≤ ∑ z ∈ T, v z
    exact hle
  apply le_trans _ (h T hT ht)
  change (∑ i, q i) ≤ _
  refine le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hv)) ?_
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let y := ∑ z ∈ T, g z i
  have he : y-x i+1 ≤ Real.exp y / Real.exp (x i) := by
    rw [← Real.exp_sub]; exact Real.add_one_le_exp _
  rw [le_div_iff₀ (Real.exp_pos _)] at he
  have hh := mul_le_mul_of_nonneg_left he (hp i)
  change q i + (q i*y - q i*x i) ≤ p i * Real.exp y
  unfold q
  linarith only [hh]

theorem scaled_fractions {r : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hd : Admits C S d)
    (h : ∀ T ⊆ S, C T → ∑ i, p i * Real.exp (∑ z ∈ T, g z i) ≤ Real.exp (T.card * r)) :
    ∑ i, p i * Real.exp (∑ z ∈ S, d z * g z i) ≤ Real.exp ((∑ z ∈ S, d z)*r) := by
  have hh := fractions (g := fun z i => g z i - r) hp hd
  simp only [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← Finset.sum_mul,
    Real.exp_sub,← mul_div_assoc,← Finset.sum_div,div_le_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh h

end

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w : ℕ} [NeZero w] {g : Grid δ n}
  {A : Op X} {ρ β : ℝ} {S : Finset X}

theorem Law.fractional (h : Law g w ρ β A) (ha : A.IsSymm)
    (hw : 4*w ≤ n) {d : X → ℝ}
    (hd : Admits (Separate g w) S d) :
    ∑ i, Gibbs A β i i * Real.exp (∑ z ∈ S, d z * observed g w i z) ≤
      Real.exp ((∑ z ∈ S, d z)*(10^11*(ρ*(4*(w:ℝ))^Fintype.card I))) := by
  apply scaled_fractions (prob_nn β ha) hd
  intro T _ hT
  have h' := h.plus T hT
  simp only [mgf_eq,mask_potential g hw,size,mul_comm _ (Gibbs A β _ _)] at h'
  exact h'.trans_eq (by congr 1; ring)

end AH.Swarm
