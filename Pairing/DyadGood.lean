module

public import Pairing.DyadPrice
public import Pairing.DyadPrefix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Many good scales with an exponentially small failure probability -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : ℕ → Finset B} {h : ℕ → ℝ}
local notation "c₀" => (fun i => feePeak 𝒮 p u (D (i+1)) (h i))

theorem choose_many {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hK : 0 ≤ K)
    (hs : ∑ j ∈ range (2*m), f j < K*m) :
    ∃ e : Fin m ↪ ℕ, ∀ i, e i < 2*m ∧ f (e i) ≤ K := by
  let A := (range (2*m)).filter fun j => f j ≤ K
  let B := (range (2*m)).filter fun j => ¬ f j ≤ K
  have he : A.card + B.card = 2*m :=
    (card_filter_add_card_filter_not ..).trans (card_range _)
  have hm : m ≤ A.card := by
    by_contra! hn
    apply hs.not_ge
    have h : (m:ℝ) ≤ B.card := by exact_mod_cast (show m ≤ B.card by omega)
    apply (mul_le_mul_of_nonneg_left h hK).trans
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s := B) (fun j hj => le_of_not_ge (mem_filter.mp hj).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun j _ _ => hf j)
  have ht : m ≤ Fintype.card A := hm.trans_eq (Fintype.card_coe _).symm
  let g : Fin m ↪ Fin (Fintype.card A) := ⟨fun i => ⟨i.val,i.isLt.trans_le ht⟩,fun _ _ he =>
    Fin.ext (congrArg (@Fin.val (Fintype.card A)) he)⟩
  let a := g.trans (Fintype.equivFin A).symm.toEmbedding
  refine ⟨a.trans (Function.Embedding.subtype (· ∈ A)),fun i => ?_⟩
  have h := mem_filter.mp (a i).property
  exact ⟨mem_range.mp h.1,h.2⟩

def manyPeaks (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ)
    (D : ℕ → Finset B) (h : ℕ → ℝ) (m : ℕ) (K : ℝ) (w : Word B I) :=
  ∃ e : Fin m ↪ ℕ, ∀ i, e i < 2*m ∧ peak 𝒮 p u (D (e i+1)) w ≤ 4*K*h (e i)

theorem good_scales (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : Ordered 𝒮) (hm : Monotone D) (he : D 0 = ∅) (hs : ∀ j, 1 ≤ h j)
    (hd : ∀ j, 2*h j ≤ h (j+1))
    (ht : ∀ j < 2*m, elapsed u (D (j+1)) ≤ 8*(h j)^2) (hK : 0 ≤ K) :
    restricted (drift p) u (fun w => ¬manyPeaks 𝒮 p u D h m K w) ≤
      (shellCost I)^(2*m) * Real.exp (-(K*m)) := by
  apply le_trans _ (shell_charge hp hu hc hm hs ht (K*m))
  apply restricted_le (drift_nn hp) hu
  intro w hw
  by_contra! hn
  have h₀ (i : ℕ) : 0 ≤ c₀ i w :=
    div_nonneg peak_nn (mul_nonneg (by norm_num) (zero_le_one.trans (hs _)))
  have hh := (sum_peaks (p := p) (u := u) (w := w) (𝒮 := 𝒮) hm he hs hd (2*m)).trans_lt
    (mul_lt_mul_of_pos_left hn (by norm_num : (0:ℝ) < 2))
  rw [← mul_assoc] at hh
  obtain ⟨e,he⟩ := choose_many h₀ (by positivity) hh
  refine hw ⟨e,fun i => ⟨(he i).1,?_⟩⟩
  have hi : 0 < h (e i) := zero_lt_one.trans_le (hs _)
  exact ((div_le_iff₀ (by positivity : 0 < 2*h (e i))).mp (he i).2).trans_eq (by ring)

end AH.Census.Group.Heat.Motion
