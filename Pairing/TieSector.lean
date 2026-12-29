module

public import Pairing.TieCarry
public import Pairing.TieDelta
import Mathlib.Tactic.Abel

/-! # All conserved observables of the binomial current under the unbounded representation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

variable {u v c : E → ℤ} {x y' : E → Off}

variable {G K} {A : Type} [AddCommGroup A]

theorem Determined.sector (hd : K.Determined G) (M : (E → ℤ) →+ A)
    (hm : ∀ i x, K.takes i x → M (delta (K.used i) x) = 0) (f : A → ℝ) :
    HasSum (fun r => K.entry G r * f (M (r.2.1+r.2.2)))
      (∑ t ∈ base G.n, (∏ e, coeff (G.n e) (t e)) * f (M t)) :=
  hd.transfer (fun t => f (M t)) fun _ _ _ _ _ h c => congrArg f (h.add M hm c)

theorem Determined.total (hd : K.Determined G) :
    HasSum (K.entry G) (∏ e, (2:ℝ)^(G.n e)) := by
  simpa only [mul_one,binomial_mass] using hd.transfer (fun _ => 1)
    (fun _ _ _ _ _ _ _ => rfl)

theorem Control.weight {d : I → ℕ} {κ γ : ℝ} (h : K.Control G d κ γ)
    (hd : K.Determined G) : Weight (K.entry G) :=
  ⟨h.entry_nn,hd.total.summable⟩

def divergence {C : Type} (i j : E → C) : (E → ℤ) →+ (C → ℝ) where
  toFun := Tie.div i j
  map_zero' := by simp [Tie.div]
  map_add' u v := by simp [Tie.div,add_smul,sum_add_distrib]

theorem Determined.at_source {C : Type} [Fintype C] (hd : K.Determined G) (i j : E → C)
    (D : C → ℝ) (hm : ∀ b x, K.takes b x → Tie.div i j (delta (K.used b) x) = 0)
    (M : (E → ℤ) →+ A) (hz : ∀ b x, K.takes b x → M (delta (K.used b) x) = 0)
    (f : A → ℝ) :
    HasSum (fun r => if Tie.div i j (r.2.1+r.2.2) = D then
        K.entry G r * f (M (r.2.1+r.2.2)) else 0)
      (∑ t ∈ base G.n, Tie.weight i j G.n D t * f (M t)) := by
  let N := divergence i j
  have hr := hd.transfer (fun t => if Tie.div i j t = D then f (M t) else 0) (by
    intro F u v T J h c
    dsimp only
    rw [h.add M hz c,show Tie.div i j (c+u) = Tie.div i j (c+v) from h.add N hm c])
  simp only [Tie.weight,ite_mul,mul_ite,mul_zero,zero_mul] at hr ⊢
  exact hr

end Kit
end AH.Tie
