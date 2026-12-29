module

public import Pairing.CubeMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Annealed estimates when the opening, the available edges and the obstructions are correlated -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

variable [Fintype I] {K : ℕ} {Z₀ : Ω → Finset I} {W₀ : Ω → Finset E}
  {c₁ c₂ : ℝ}

variable {α H₀ B₀ : ℝ} {k : ℕ} {H : Mass Ω} {Λ : Type} {π : Mean Λ}
  {T : Λ → Map n u v a b}

def exactTrip (T : Λ → Map n u v a b) (loc : I → Cell n) (cost : I → ℕ)
    (Z₀ : Ω → Finset I) (o : Ω) (i : Λ) := fill (T i) loc cost (Z₀ o)

variable {A₀ : Ω → Finset E} {N : Ω → E → ℕ} {t : Ω → E → ℤ}

theorem average_accept
    (h : bill H K d q (2*H.total) cost Z₀ (fun o => high (A₀ o) (N o) k (t o)))
    (hset : Settings α d q δ ε k) (hs : Labels loc cost K) (hu : degree u d)
    (ht : Expedition π T α B₀) :
    H.total/2 ≤ H.sum (fun o => Route.success π (exactTrip T loc cost Z₀ o)
      (A₀ o) (N o) k (t o)) := by
  unfold Route.success
  rw [H.commute π (fun i o => bit ((exactTrip T loc cost Z₀ o i).ok
    (high (A₀ o) (N o) k (t o))))]
  exact (π.const _).symm.le.trans (π.mono fun i => h.accept hset hs hu (ht.slope i))

theorem average_charge
    (h : bill H K d q H₀ cost Z₀ (fun o => high (A₀ o) (N o) (k+1) (t o)))
    (hset : Settings α d q δ ε k) (hs : Labels loc cost K) (hu : degree u d)
    (ht : Expedition π T α B₀) (hb : 0 ≤ H₀) :
    H.sum (fun o => Route.charge π (exactTrip T loc cost Z₀ o) (A₀ o) (N o) k δ (t o)) ≤
      H₀ * B₀ := by
  let f := fun i j o => Route.collision (exactTrip T loc cost Z₀ o i)
    (exactTrip T loc cost Z₀ o j) δ (high (A₀ o) (N o) (k+1) (t o))
  have h₁ (i) (j) : H.sum (f i j) ≤
      H₀ * Real.exp (α*closeSum (projected (T i)) (projected (T j))) :=
    h.collision hset hs hu (ht.slope i) (ht.slope j) hb
  have he := π.mono fun i => π.mono (h₁ i)
  simp only [Mean.scale] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left ht.price hb))
  change H.sum (fun o => π (fun i => π (fun j => f i j o))) ≤ _
  rw [H.commute π (fun i o => π (fun j => f i j o))]
  exact (π.congr fun i => H.commute π (f i)).le

end AH.Cubic
