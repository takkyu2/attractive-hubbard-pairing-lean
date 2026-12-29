module

public import Pairing.CubeShield
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint subset prices for the two shadow boundaries and high currents -/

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

def spillSize := 65^4

structure Labels (loc : I → Cell n) (cost : I → ℕ) (K : ℕ) : Prop where
  pos : ∀ i, 1 ≤ cost i
  bound : ∀ S : Finset I, ∀ l : ℕ, (∀ i ∈ S, cost i = l) → S.card ≤ K * (S.image loc).card

omit [Fintype I] in
theorem Labels.local_grant (h : Labels loc cost K) (hf : Upper F) (hg : Upper G)
    (a b : Cell n) : Local loc cost K width (fun i => grant F G a b (loc i) (cost i)) :=
  ⟨h.pos,h.bound,fun i => grant_size _ _ _ _ _ (h.pos i),
    fun i _ hi => grant_near hf hg (h.pos i) hi⟩

omit [Fintype E] in
theorem stains (hu : degree u d) : Local u (fun _ => 1) d spillSize
    (fun e => ball (u e) 32) := by
  refine ⟨fun _ => le_rfl,fun S _ _ => hu S,fun e => ?_,fun e x hx => ?_⟩
  · simpa only [Nat.mul_one,spillSize] using ball_card (u e) 32
  rw [reverse]
  exact (inside.mp hx).trans (by decide)

def outsidePrice (K : ℕ) (q : ℝ) (cost : I → ℕ) (i : I) := toll K width q ^ cost i
def insidePrice (d : ℕ) (q : ℝ) (_ : E) := toll d spillSize q

theorem guard_sparse (hs : Labels loc cost K) (hu : degree u d) (hf : Upper F) (hg : Upper G)
    (hc : 0 ≤ c₁) (hd : 0 ≤ c₂) (hq : 0 < q) (h₁ : q ≤ 1)
    (hz : Grants μ Z₀ (c₁^2) (outsidePrice K (q^2) cost))
    (hw : Grants μ W₀ (c₂^2) (insidePrice d (q^2))) (a b : Cell n) :
    Sparse μ (fun o => guard F G a b (Z₀ o) loc cost u (W₀ o)) (c₁*c₂) (2*q) := by
  have hp := pow_pos hq 2
  have hh := pow_le_one₀ hq.le h₁ (n := 2)
  have h₂ := (hs.local_grant hf hg a b).law hp hh (sq_nonneg c₁) hz
  have h₃ := (stains hu).law (μ := μ) (Z := W₀) hp hh (sq_nonneg c₂)
    (by unfold insidePrice at hw; simpa only [pow_one] using hw)
  exact h₂.union h₃ hc hd hq.le

end AH.Cubic
