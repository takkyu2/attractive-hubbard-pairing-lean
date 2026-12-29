module

public import Pairing.Coarse
public import Pairing.Tariff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniformly test every local event of the determinant-square measure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Records

variable {X I J : Type} [Fintype X] [Fintype J] [AddCommGroup X] [Fintype I] (e : J ↪ X)
  (δ : I → X) (a b l : ℝ) {n : ℕ}

abbrev State (J : Type) (n : ℕ) := Coord n → Fock J

def law (z : State J n) (R : Tape n J) : ℝ :=
  ∏ k, price e δ (z (k-1)) (z k) a b (dt (side n)) l (R k)

def major (f : Tape n J → ℝ) :=
  ∑ z : State J n, ∑ R, f R * law e δ a b l z R

def seen (T : Record X (side n)) : Tape n J := observe e ∘ tape T

def measured (t U μ β : ℝ) (i : I) (f : Tape n J → ℝ) :=
  ∑ T, f (seen e T) * (mass U β T * (Sweep.spacetime δ t U μ β i T).det ^ 2)

variable {δ a b l} {t U μ β : ℝ}

theorem law_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (z : State J n) (R : Tape n J) :
    0 ≤ law e δ a b l z R :=
  prod_nonneg (fun _ _ => price_nn _ _ _ _ hl ha hb (by unfold dt; positivity) _)

theorem domination (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hl : 1 < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (f : Tape n J → ℝ), N = side n → side n = m+m →
    (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
    measured e δ t U μ β i f ≤
      (2*Z δ t U μ β) * major e δ (β*U/2) (β*t) l f + ε := by
  filter_upwards [coarse (σ := Mark J) δ t U μ β i hε,priced_visible e hs ht hU hμ hβ hl]
    with N hv hp n m f hn hm hf hf'
  subst N
  have h := hv n (fun _ => observe e) f rfl (fun R => by rw [abs_of_nonneg (hf R)]; exact hf' R)
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)).trans (add_le_add ?_ le_rfl)
  rw [major,sum_comm (s := (univ : Finset (State J n))),Finset.mul_sum]
  refine sum_le_sum fun R _ => ?_
  change f R * (Wire.cycleProd (visible e δ t U μ β (dt (side n)) ∘ R)).trace ≤ _
  rw [resolve e,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (2*Z δ t U μ β)]
  have h₀ : 0 ≤ l := zero_le_one.trans hl.le
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Wire.priced_cycle hm (by unfold side at hm; omega)
    (fun k => price_nn e δ (z (k-1)) (z k) h₀ (by positivity : 0 ≤ β*U/2)
      (by positivity : 0 ≤ β*t) (by unfold dt; positivity : 0 ≤ dt (side n)) (R k))
    (fun k => hp m (z (k-1)) (z k) (R k) hm))) (hf R)

end AH.Census
