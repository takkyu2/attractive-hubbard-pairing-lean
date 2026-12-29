module

public import Pairing.MixedExceptions
public import Pairing.Chance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Unobserved activity and clock exceptions in the same estimate -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype B] [Nonempty B] (e : J ↪ X) (i : I) (δ : I → X) (F : J → C)
  {n : ℕ} (S : Finset (Coord n)) (A : C → Finset (Coord n)) (D : C → B → Finset (Coord n))

def failureFactor (a r : ℝ) (P : State J n → C → Tape n J → Prop)
    (z : State J n) (c : C) (R : Tape n J) : ℝ :=
  if fails F c S (A c) (D c) z a r then 1 else if P z c R then r else 0

variable {δ F} {t U μ β ε r : ℝ} {M : ℕ}

theorem record_bound (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hb : (Fintype.card B:ℝ) ≤ r) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (E : ℝ)
      (A : C → Finset (Coord n)) (D : C → B → Finset (Coord n))
      (P : State J n → C → Tape n J → Prop) (f : Tape n J → ℝ),
      N = side n → side n = m+m → duration S (β*scale t U) ≤ E →
      (∀ c b, 4 * duration S (β*scale t U) + r^2 * duration (S ∩ A c) (β*scale t U) +
        r * duration (S ∩ D c b) (β*scale t U) ≤ E) →
      (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ z c, ¬ fails F c S (A c) (D c) z (β*U/2) r →
        r^2 * chance (trialLaw F c S z (dt N*(β*U/2))) (P z c) ≤ 1) →
      (∀ z R, legal e δ S z R → 0 < f R → ∀ c,
        ¬ fails F c S (A c) (D c) z (β*U/2) r → P z c (recordOf F R c)) →
      sample e S δ t U μ β i f ≤
        (2*Z δ t U μ β) * (2*(r⁻¹)^Fintype.card C * ceilingCost S E (Fintype.card I) M J) + ε := by
  filter_upwards [mixed_exceptions (B := B) e i hs ht hU hcold hμ hβ hF hw hm hε]
    with N h n m S E A D P f hn heq hd hp hf₁ hf₂ hP hobs
  subst N
  have hr' : 0 < r := by linarith
  apply h n m S r E f (fun c b => peak (A c) (D c b) r)
    (failureFactor F S A D (β*U/2) r P) rfl heq hr' hf₁ hf₂
  · exact fun c b i => lt_of_lt_of_le (by norm_num) (peak_lb _ _ hr i)
  · exact hd
  · exact fun c b => (peak_power _ _ _ (by unfold scale; positivity) hr).trans (hp c b)
  · intro z c R
    unfold failureFactor
    split_ifs <;> positivity
  · intro z c
    by_cases hh : fails F c S (A c) (D c) z (β*U/2) r
    · simp only [failureFactor,ite_eq_left hh,one_pow,one_mul,
        trial_one _ _ _ _ (by unfold dt; positivity : 0 ≤ dt (side n) * (β*U/2))]
      exact le_rfl
    simp only [failureFactor,ite_eq_right hh,chance_charge]
    exact hP z c hh
  intro z R hl hf c
  unfold failureFactor
  split
  · rename_i hh
    rw [one_mul]
    exact failure_score F c S (A c) (D c) z (by positivity) hr hg hb hh
  rename_i hh
  rw [ite_eq_left (hobs z R hl hf c hh)]
  apply mul_le_mul_of_nonneg_left _ hr'.le
  rw [← mul_one (Fintype.card B : ℝ),← nsmul_eq_mul,← card_univ (α := B),← sum_const]
  exact sum_le_sum fun b _ => (Real.one_le_exp_iff.mpr (area_pos F c S z
    (by positivity))).trans (area_le F c S z (by linarith only [hg,hr])
      (fun i => le_trans (by norm_num) (peak_lb _ _ hr i)))

end AH.Census.Group
