module

public import Pairing.Slab
public import Pairing.IdleBoard
import Mathlib.Tactic.Positivity

/-! # Prices of the interior, boundary, and unexamined part of a time circle -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Records Wire

variable {n : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) (S : Finset (Coord n)) (δ : I → X) (z w : Fock J) (a b l u : ℝ)

def pause (i : Coord n) : ℝ := if rim S i then 4 else if z = w then 1 else 0

def ticket (i : Coord n) (p : Mark J) : ℝ :=
  if i ∈ S then price e δ z w a b u l p else if p = none then pause S z w i else 0

variable {a b l u}

theorem pause_nn (i : Coord n) : 0 ≤ pause S z w i := by
  unfold pause
  split_ifs <;> norm_num

theorem ticket_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hu : 0 ≤ u) (i : Coord n) (p : Mark J) :
    0 ≤ ticket e S δ z w a b l u i p := by
  unfold ticket
  split
  · exact price_nn _ _ _ _ hl ha hb hu _
  split
  · exact pause_nn ..
  exact le_rfl

variable {δ} {t U μ β : ℝ}

theorem priced_ticket (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hl : 1 < l) :
    ∀ᶠ N in atTop, ∀ (m n : ℕ) (S : Finset (Coord n)) (z w : Fock J) (i : Coord n) (p : Mark J),
    N = m+m → 0 < m →
    Priced m (2*Z δ t U μ β) (ticket e S δ z w (β*U/2) (β*t) l (dt N) i p)
      (screen e S (i-1) z * panel e S δ t U μ β (dt N) i p * screen e S i w) := by
  have hz := Z_pos δ t U μ β
  filter_upwards [priced_visible e hs ht hU hμ hβ hl,silence (H_symm δ t U μ) β,
    rim_price (H_symm δ t U μ) hβ] with N hv hi hr m n S z w i p hn hm
  have hZ : 0 ≤ 2*Z δ t U μ β := by positivity
  by_cases h : i ∈ S
  · have h₁ : live S (i-1) := Or.inr (by simpa using h)
    rw [ticket,ite_eq_left h,panel_open _ _ _ _ _ _ _ _ h,on_site _ _ h₁,
      on_site _ _ (show live S i from Or.inl h)]
    exact hv m z w p hn
  rw [ticket,ite_eq_right h,panel_closed _ _ _ _ _ _ _ _ h]
  by_cases hp : p = none
  · rw [ite_eq_left hp,ite_eq_left hp,pause]
    by_cases he : rim S i
    · rw [ite_eq_left he]
      exact hr m _ _ hn (screen_bound e S _ z) (screen_bound e S _ w)
    have h₀ : ¬live S (i-1) := fun k => he ⟨h,Or.inl k⟩
    have h₁ : ¬live S i := fun k => he ⟨h,Or.inr k⟩
    rw [ite_eq_right he,off_site _ _ h₀,off_site _ _ h₁]
    by_cases hz : sentinel J = z
    · by_cases hw : sentinel J = w
      · rw [ite_eq_left hz,ite_eq_left hw,ite_eq_left (hz.symm.trans hw),one_mul,mul_one]
        exact hi m hn
      rw [ite_eq_right hw,mul_zero]
      exact null_price m hm hZ
    rw [ite_eq_right hz,zero_mul,zero_mul]
    exact null_price m hm hZ
  rw [ite_eq_right hp,ite_eq_right hp,mul_zero,zero_mul]
  exact null_price m hm hZ

end AH.Census
