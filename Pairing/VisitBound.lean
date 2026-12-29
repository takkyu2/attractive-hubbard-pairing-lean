module

public import Pairing.VisitColumn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A bound on oscillation from measurements integrated over both times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

local notation "Γ" => spatial g i
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "W₀" => envelope (length (m := m) g) b
local notation "W₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}
variable {x y : Label m X} {z : Coord m} {w : Point X I (side n)}
  {c d : Fin (side n)} {s s' : Stamp (side n) (width X I)} {p : X}
local notation "B" => spanTime X I
local notation "ℓ" => edgeMeasure (tail δ) t β k T
local notation "r₀" => edgeMeasure (head δ) t β k T
local notation "u₀" => (dt (side n)*(β*t))
local notation "𝒬" => (fun u : Point X I (side n) => ∑ w, r₀ x w * Q₀ w u)
local notation "a₀" => (β*t/(side m:ℝ))

theorem visit_motion (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hM : (M₀).det ≠ 0)
    (h : ∀ j, c ≤ j → j ≤ d → j ∈ band n k z ∧ T j = none)
    (hs : B c d s) (hs' : B c d s') (w : Point X I (side n)) (p : X) :
    Q₀ w (s,p) ≤ Q₀ w (s',p) +
      (1+2 * ∑ u : Point X I (side n), ℓ (z,u.2) u * Q₀ w u) := by
  have hn (u : Point X I (side n)) : 0 ≤ ℓ (z,u.2) u * Q₀ w u :=
    mul_nonneg ((edgeMeasure_contact ht hβ _ _).nn _) (((Γ).lift_nn _ _ (M₀)⁻¹).pos _ _)
  have hh := variation (A := B c d) (fun j => Q₀ w (j,p))
    (fun j => (if w.1 = j then 1 else 0) + 2 * ∑ q : X, ℓ (z,q) (j,q) * Q₀ w (j,q))
    (fun j => add_nonneg (by split <;> norm_num)
      (mul_nonneg (by norm_num) (sum_nonneg fun q _ => hn (j,q))))
    (fun _ _ ha hb he => visit_step g ht hβ hμ hM h ha hb he w p)
    (fun _ _ _ ha hb hi hj => ⟨ha.1.trans hi,hj.trans hb.2⟩) s' s hs' hs
  rw [sum_add_distrib,← Finset.mul_sum] at hh
  rw [Fintype.sum_prod_type]
  simpa only [sum_ite_eq,mem_univ,ite_true] using
    (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hh))

theorem right_mass (ht : 0 < t) (hβ : 0 < β) (hd : Fintype.card I ≤ 3)
    (he : side n = side m*k) (hk : 0 < k) (x : Label m X) :
    (∑ w, r₀ x w) ≤ 7*a₀ := by
  have hh := (edgeMeasure_contact (R := T) (k := k) ht hβ (head δ) x).integrate
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  have hz := (card_filter_le _ (fun v => T v = none)).trans (band_card (k := k) x.1)
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (gate_seven hd (head δ)
    (.inl rfl) x.2) (Nat.cast_le.mpr hz) (Nat.cast_nonneg _) (by norm_num))
    (by unfold dt; positivity)).trans_eq ?_)
  rw [dt,he,Nat.cast_mul]
  field_simp

theorem InverseBound.basic_pair (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (hb : 2 ≤ b) (hx : valid₀ x) (y : Label m X) :
    tension (ℓ y) (r₀ x) Q₀ ≤ A₉ := by
  have hh : 1 ≤ b/2 := by linarith
  refine (hv.lifted g (by linarith) x y (.inl hx) _ _ (.inr rfl) (.inl rfl)).trans ?_
  refine mul_le_of_le_one_right hv.nonneg ?_
  exact (rate_upper (zero_lt_one.trans_le hh) _).trans
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hh) |>.trans_eq (one_div_one))

theorem InverseBound.oscillation (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hd : Fintype.card I ≤ 3) (he : side n = side m*k) (hk : 0 < k)
    (hb : 2 ≤ b) (hx : valid₀ x)
    (h : ∀ j, c ≤ j → j ≤ d → j ∈ band n k z ∧ T j = none)
    (hs : B c d s) (hs' : B c d s') (p : X) :
    𝒬 (s,p) ≤ 𝒬 (s',p) + (7*a₀ + 2 * Fintype.card X * A₉) := by
  have hn := (edgeMeasure_contact (R := T) (k := k) ht hβ (head δ) x).nn
  have hh := sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_left (visit_motion g ht hβ hμ hv.1 h hs hs' w p) (hn w)
  simp only [mul_add,mul_one,mul_left_comm (r₀ x _) (2:ℝ),sum_add_distrib,← Finset.mul_sum] at hh
  refine hh.trans (add_le_add le_rfl (add_le_add (right_mass ht hβ hd he hk x) ?_))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  trans ∑ q : X, tension (ℓ (z,q)) (r₀ x) Q₀
  · simp only [tension,Finset.mul_sum]
    rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun q u =>
      ∑ w, ℓ (z,q) u * (r₀ x w * Q₀ w u))]
    refine sum_le_sum fun u _ => le_trans ?_ (single_le_sum
      (f := fun q => ∑ w, ℓ (z,q) u * (r₀ x w * Q₀ w u))
      (fun q _ => sum_nonneg fun w _ => mul_nonneg ((edgeMeasure_contact ht hβ _ _).nn _)
        (mul_nonneg (hn w) (((Γ).lift_nn _ _ (M₀)⁻¹).pos _ _))) (mem_univ u.2))
    exact sum_le_sum fun w _ => le_of_eq (mul_left_comm ..)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
    fun q _ => hv.basic_pair g hb hx (z,q)

end AH.Sweep.Beacon
