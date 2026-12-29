module

public import Pairing.DyadicMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One logarithmic witness for a physical test, with or without the shortcut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

variable {u : Bool → C} {x y : C}

theorem small_port (h : port d u x ≤ l) : port (metric d) u x ≤ compact l := by
  rcases le_total (d x (u false)) (d x (u true)) with e|e
  · rw [port,min_eq_left e] at h
    exact (min_le_left ..).trans (mono h)
  rw [port,min_eq_right e] at h
  exact (min_le_right ..).trans (mono h)

theorem small_route (h : route d u x y ≤ l) : route (metric d) u x y ≤ compact l + compact l := by
  rw [route] at h ⊢
  rcases min_choice (d x y) (port d u x + port d u y) with he|he
  · rw [he] at h
    exact (min_le_left ..).trans ((mono h).trans (Nat.le_add_right ..))
  rw [he] at h
  exact (min_le_right ..).trans (Nat.add_le_add (small_port (by omega)) (small_port (by omega)))

theorem shift {d' : C → C → ℕ}
    (h : UniformTest μ d r P a)
    (hh : ∀ x y, d x y ≤ r+1+(r+1) → d' x y ≤ k+1+(k+1)) :
    UniformTest μ d' k P a :=
  fun S hs => h S fun x hx y hy e =>
    lt_of_not_ge fun hxy => (hs x hx y hy e).not_ge (hh _ _ hxy)

theorem rounded (hl : r+1 ≤ 2^l) : compact (r+1+(r+1)) ≤ 2*l+2 := by
  rw [le_iff,show 2*l+2 = 2*(l+1) by omega,even,pow_succ]
  omega

theorem tested [Fintype C] (h : UniformTest μ d r P a)
    (hl : r+1 ≤ 2^l) (ha : 0 ≤ a) (hp : 0 ≤ p) (he : a ≤ p^(2*l+2)) :
    Rare μ (metric d) (fun o => univ.filter (P o)) p := by
  apply UniformTest.rare (shift (k := 2*l+1) h ?_) ha hp he
  intro x y hx
  exact ((mono hx).trans (rounded hl)).trans (by omega)

theorem pin_test [Fintype C] (h : UniformTest μ (route d u) r P a)
    (hl : r+1 ≤ 2^l) (ha : 0 ≤ a) (hp : 0 ≤ p) (he : a ≤ p^(2*l+2)) :
    Rare μ (route (metric d) u) (fun o => univ.filter (P o)) p := by
  apply UniformTest.rare (shift (k := 2*l+1) h ?_) ha hp he
  intro x y hx
  exact (small_route hx).trans (Nat.add_le_add (rounded hl) (rounded hl))

end Dyadic

end AH.Veil
