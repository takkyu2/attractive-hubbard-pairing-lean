module

public import Pairing.CubeSwarm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The volume-free lower bound in terms of the two probabilistic inputs -/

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

variable {J : Type} [Fintype J] {D₀ : J → Cell n → ℝ}

namespace Swarm
variable {S : Swarm n E I J} {A₁ : ℝ}

theorem floor (hr : S.openRoads u v loc cost)
    (ht : Expedition π T α B₀) (hset : Settings α d q δ ε k)
    (hs : Labels loc cost K) (hu : degree u d)
    (hp : S.purchased u v q d K k cost S.D (2*(S.base u v).total))
    (hm : S.purchased u v q d K (k+1) cost (fun i => S.D i - delta a b)
      (A₁*(S.base u v).total))
    (ha : 0 ≤ A₁) (hb : 0 ≤ B₀) :
    (S.base u v).total ≤ (A₁*B₀+1)^2 * (S.plus u v a b).total := by
  have h₁ := average_accept (T := T) (π := π) (cost := cost) (loc := loc) (k := k) (q := q) (d := d) (K := K) (Ω := State E J)
    (H := S.base u v) (A₀ := fun z : State E J => S.free z.1)
      (N := fun z : State E J => S.N z.1) (t := fun z : State E J => z.2) (Z₀ := fun z : State E J => S.marks z.1)
      hp hset hs hu ht
  have h₂ := average_charge (T := T) (π := π) (cost := cost) (loc := loc) (k := k) (q := q) (d := d) (K := K) (Ω := State E J)
    (H := S.minus u v a b) (A₀ := fun z : State E J => S.free z.1)
      (N := fun z : State E J => S.N z.1) (t := fun z : State E J => z.2) (Z₀ := fun z : State E J => S.marks z.1)
      (H₀ := A₁*(S.base u v).total) hm hset hs hu ht
        (mul_nonneg ha (S.base u v).nn)
  change (S.base u v).total/2 ≤ (S.base u v).sum (S.sent π T loc cost k) at h₁
  change (S.minus u v a b).sum (S.debt π T loc cost k δ) ≤
      A₁*(S.base u v).total*B₀ at h₂
  have h₃ := S.compare hr ht hset.window (A₁*B₀+1)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(A₁*B₀+1) by positivity)
  linarith

end Swarm
end AH.Cubic
