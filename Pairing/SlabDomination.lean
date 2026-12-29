module

public import Pairing.SlabEdges
import Mathlib.Tactic.Positivity

/-! # Keep exactly the full thermal evolution outside the observation windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Records

variable {n : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) (S : Finset (Coord n)) (δ : I → X) (a b l : ℝ)

def sample (t U μ β : ℝ) (i : I) (f : Tape n J → ℝ) :=
  ∑ T, f (readout (shown e S) T) * (mass U β T * (Sweep.spacetime δ t U μ β i T).det ^ 2)

def census (f : Tape n J → ℝ) :=
  ∑ z : State J n, ∑ R, f R *
    ∏ i, ticket e S δ (z (i-1)) (z i) a b l (dt (side n)) i (R i)

variable {δ a b l} {t U μ β : ℝ}

theorem window_bound (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hl : 1 < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (f : Tape n J → ℝ),
    N = side n → side n = m+m → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
    sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) * census e S δ (β*U/2) (β*t) l f + ε := by
  filter_upwards [coarse (σ := Mark J) δ t U μ β i hε,priced_ticket e hs ht hU hμ hβ hl]
    with N hv hp n m S f hn hm hf hf'
  subst N
  have h := hv n (shown e S) f rfl (fun R => by rw [abs_of_nonneg (hf R)]; exact hf' R)
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)).trans (add_le_add ?_ le_rfl)
  rw [census,sum_comm (s := (univ : Finset (State J n))),Finset.mul_sum]
  refine sum_le_sum fun R _ => ?_
  change f R * (Wire.cycleProd (fun k => panel e S δ t U μ β (dt (side n)) k (R k))).trace ≤ _
  rw [resolve_band e S,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (2*Z δ t U μ β)]
  have h₀ : 0 ≤ l := zero_le_one.trans hl.le
  have hd : 0 < m := by unfold side at hm; omega
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Wire.priced_cycle hm hd
    (fun k => ticket_nn e S δ (z (k-1)) (z k) (by positivity : 0 ≤ β*U/2)
      (by positivity : 0 ≤ β*t) h₀ (by unfold dt; positivity : 0 ≤ dt (side n)) k (R k))
    (fun k => hp m n S (z (k-1)) (z k) k (R k) hm hd))) (hf R)

end AH.Census
