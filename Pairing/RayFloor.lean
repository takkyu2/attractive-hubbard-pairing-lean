module

public import Pairing.RayMap
import Mathlib.Tactic.Positivity

/-! # Volume-independent cubic comparison with no remaining geometric assumptions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function


variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

structure Scale (q : ℝ) (k : ℕ) : Prop where
  data : ∃ δ ε, Settings RayPath.rate (7^4) q δ ε k

theorem scales : ∃ q k, Scale q k := by
  obtain ⟨q,δ,ε,k,h⟩ := settings RayPath.rate_pos (7^4)
  exact ⟨q,k,⟨δ,ε,h⟩⟩

variable {q A₁ : ℝ} {k K : ℕ} {J I : Type} [Fintype I] [Fintype J]
  {S : Swarm n (Link n) I J} {loc : I → Cell n} {cost : I → ℕ}

omit [Fintype I] [Fintype J] in
theorem Scale.pos (h : Scale q k) : 0 < q ∧ q ≤ 1 ∧ 0 < k := by
  obtain ⟨δ,ε,h⟩ := h.data
  exact ⟨h.rare,h.bound,h.window.1⟩

theorem Scale.opening (h : Scale q k) (hs : Labels loc cost K)
    (hr : S.openRoads Link.src Link.dst loc cost)
    (hp : S.purchased Link.src Link.dst q (7^4) K k cost S.D (2*(S.base Link.src Link.dst).total))
    (hm : S.purchased Link.src Link.dst q (7^4) K (k+1) cost
      (fun i => S.D i - Route.delta a b) (A₁*(S.base Link.src Link.dst).total))
    (ha : 0 ≤ A₁) :
    (S.base Link.src Link.dst).total ≤ (A₁*2+1)^2 * (S.plus Link.src Link.dst a b).total := by
  obtain ⟨δ,ε,h⟩ := h.data
  obtain ⟨Λ,π,T,ht⟩ := RayPath.mission a b
  exact Swarm.floor hr ht h hs (Link.bound n) hp hm ha (by norm_num)

end AH.Cubic
