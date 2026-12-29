module

public import Pairing.DyadicPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembling spatial tails with polynomially many choices and a joint cost per center -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

open Census.Group.Heat.Motion Filter Topology

def Schedule (m : ℕ) (b c p : ℝ) (j k : ℕ) :=
  ∀ r : ℕ, (r:ℝ)+1 ≤ c*(m:ℝ)^k →
    ∃ l : ℕ, r+1 ≤ 2^l ∧ b*(m:ℝ)^j*Real.exp (-(fourth m)) ≤ p^(2*l+2)

theorem schedule (hp : 0 < p) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) (j k : ℕ) :
    ∀ᶠ m in atTop, Schedule m b c p j k := polynomial hp hb j k

variable {b c : ℝ} [Fintype C] (hs : Schedule m b c p j k)
    (hr : (r:ℝ)+1 ≤ c*(m:ℝ)^k) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hc : a ≤ b*(m:ℝ)^j*Real.exp (-(fourth m)))

include hs hr hp ha hc

theorem Schedule.rare (h : UniformTest μ d r P a) :
    Rare μ (metric d) (fun o => univ.filter (P o)) p := by
  obtain ⟨l,hl,he⟩ := hs _ hr
  exact tested h hl ha hp (hc.trans he)

theorem Schedule.route_rare {u : Bool → C} (h : UniformTest μ (route d u) r P a) :
    Rare μ (route (metric d) u) (fun o => univ.filter (P o)) p := by
  obtain ⟨l,hl,he⟩ := hs _ hr
  exact pin_test h hl ha hp (hc.trans he)

end Dyadic

end AH.Veil
