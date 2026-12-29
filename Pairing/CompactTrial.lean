module

public import Pairing.Feather
public import Pairing.SelectedTrial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A strictly negative trial with a prescribed zero set -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Jastrow Split Copy

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {C : Iso X X} {p q : X → ℝ} {δ : I → X} {f : X → X → ℝ} {ν M a : ℝ}
local notation "V" => (Fintype.card X:ℝ)
local notation "u₀" => vector f (Real.sqrt a)

omit [Fintype I] in
theorem reduced (hf : Shape δ f (activity ν M) M) (hv : 0 < ν) (hm : 1 ≤ M) :
    Shape δ f (ν*M/100000000) M := by
  refine ⟨hf.toProfile,?_,hf.grad,hf.near⟩
  intro x
  obtain ⟨D,hd,hs⟩ := hf.sparse x
  refine ⟨D,hd,le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hs⟩
  unfold activity
  linarith only [mul_pos hv (zero_lt_one.trans_le hm)]

omit [Fintype I] in
theorem tapered_count (d : Divider id p q C)
    (hf : Shape δ f a M) (ha : 0 < a) (hq : V ≤ 64 * ∑ x, (q x)^2) :
    a/128 * (V * mass u₀) ≤ bracket u₀ (front C (double X)) := by
  simp only [double,num_eq,map_sum,d.double_outer,bracket_sum,bracket_smul]
  have hh := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (occ hf ha x).1 (sq_nonneg (q x))
  rw [← Finset.sum_mul] at hh
  apply le_trans _ hh
  linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg ha.le (mass_nonneg u₀))]

private theorem strict {P V' E N : ℝ} (hv : 0 < ν) (hm : 1 ≤ M) (hp : 0 < P) (hw : 0 < V')
    (ha : a = ν*M/100000000)
    (he : E ≤ (3168 * a^2/M + 6*(ν/1000000)*a) * (V' * P))
    (hn : a/128 * (V' * P) ≤ N) :
    2*E - ν/2*N < -(ν*(ν*M)*V'/100000000000)*P := by
  have h₁ := zero_lt_one.trans_le hm
  have h₂ : 3168 * a^2/M = 3168*ν^2*M/10000000000000000 := by
    rw [ha]; field_simp; ring
  rw [h₂,ha] at he
  rw [ha] at hn
  linarith only [he,mul_le_mul_of_nonneg_left hn hv.le,
    show 0 < ν^2*M*V'*P by positivity]

def reward (X : Type) [Fintype X] (ν M : ℝ) :=
  ν*(ν*M)*Fintype.card X/100000000000

theorem compact (hf : Shape δ f (activity ν M) M) (hs : Simple δ)
    (hd : Fintype.card I ≤ 3) (hv : 0 < ν) (hm : 1 ≤ M)
    (hp : ∀ x, (p x)^2+(q x)^2 = 1) (hq : V ≤ 64 * ∑ x, (q x)^2)
    (hg : ∀ x i, (q x-q (x+δ i))^2 ≤ ν/1000000) :
    ∃ v : Ket X, Paired v ∧ mass v = 1 ∧ (∀ x, q x = 0 → b x * v = 0) ∧
      2*bracket v (pairK δ) - ν/2 * bracket v (double X) ≤ -reward X ν M := by
  have h₁ := zero_lt_one.trans_le hm
  have ha : 0 < ν*M/100000000 := by positivity
  have hq' (x : X) : (q x)^2 ≤ 1 := by linarith only [hp x,sq_nonneg (p x)]
  obtain ⟨D,hd'⟩ := divide Function.injective_id hp
    (fun x hx => (hx ⟨x,rfl⟩).elim)
  have h := reduced hf hv hm
  have he := taper hd' hq' h ha hs hd hm hg (by positivity)
  have hn := tapered_count hd' h ha hq
  have h₀ := strict (a := ν*M/100000000) hv hm (positive f (Real.sqrt (ν*M/100000000))) (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))
    (by rfl) he hn
  let B := (2:ℝ) • pairK δ - (ν/2) • double X
  obtain ⟨v,hv',hm',hg',hb⟩ := select (B := B) (r := -reward X ν M) hd'
    (paired f (Real.sqrt (ν*M/100000000))) (by
      rw [show B = (2:ℝ) • pairK δ - (ν/2) • double X from rfl,map_sub,map_smul,map_smul,
        bracket_sub,bracket_smul,bracket_smul]
      exact h₀)
  refine ⟨v,hv',hm',hg',?_⟩
  unfold B at hb
  rwa [bracket_sub,bracket_smul,bracket_smul] at hb

end AH.Seed
