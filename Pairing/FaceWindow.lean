module

public import Pairing.FaceCoarse
import Mathlib.Tactic.Positivity

/-! # Comparison restricted to histories consistent with the projection -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

theorem window_bound (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hl : 1 < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (a : Coord n) (S : Finset (Coord n)) (f : Tape n J → ℝ),
    N = side n → side n = m+m → live S a → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
    sample a δ t U μ β i e S Q f ≤ (2*Z δ t U μ β) * tally a e S δ Q (β*U/2) (β*t) l f + ε := by
  filter_upwards [coarse (σ := Mark J) δ t U μ β i (pull e Q) hε,priced_ticket e hs ht hU hμ hβ hl]
    with N hv hp n m a S f hn hm ha hf hf'
  subst N
  have h := hv n a (shown e S) f rfl (fun R => by rw [abs_of_nonneg (hf R)]; exact hf' R)
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)).trans (add_le_add ?_ le_rfl)
  rw [tally,sum_comm (s := (univ : Finset (State J n))),Finset.mul_sum]
  refine sum_le_sum fun R _ => ?_
  change f R * clip a (fun x => duplex Q (restrict e x)) (fun k => panel e S δ t U μ β (dt (side n)) k (R k)) ≤ _
  rw [Face.resolve a e S (duplex Q) ha,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hq : duplex Q (z a)
  · rw [ite_eq_left hq,ite_eq_left hq,mul_left_comm (2*Z δ t U μ β)]
    have h₀ : 0 ≤ l := zero_le_one.trans hl.le
    have hd : 0 < m := by unfold side at hm; omega
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Wire.priced_cycle hm hd
      (fun k => ticket_nn e S δ (z (k-1)) (z k) (by positivity : 0 ≤ β*U/2)
        (by positivity : 0 ≤ β*t) h₀ (by unfold dt; positivity : 0 ≤ dt (side n)) k (R k))
      (fun k => hp m n S (z (k-1)) (z k) k (R k) hm hd))) (hf R)
  simp [hq]

end AH.Census.Face
