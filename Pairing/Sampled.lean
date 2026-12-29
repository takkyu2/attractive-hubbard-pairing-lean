module

public import Pairing.ArbitraryProbe
public import Pairing.FiberReserve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Arbitrary order of the endpoints, including independent choices in many windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open Records Wire Wire.Many

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n k : ℕ}

def probMass {l : ℕ} (T : Record X l) :=
  |mass U β T| * value (rows δ t U μ β i T)^2

theorem prob_nn {l : ℕ} (T : Record X l) :
    0 ≤ probMass δ t U μ β i T := by unfold probMass; positivity

def accepted (v w : Fin k → Fin (side n)) (x y : Fin k → X) :=
  ∑ T : Record X (side n), probMass δ t U μ β i T *
    |(probesMatrix (board δ t U μ β i T) v w x y).det|

theorem accepted_eq (v w : Fin k → Fin (side n)) (x y : Fin k → X)
    {F : Fin (side n) → Single X} (hf : ∀ j, F (v j) = (f (x j))ᵀ)
    (hg : ∀ j, F (w j) = f (y j)) :
    moment δ t U μ β i v w F = accepted δ t U μ β i v w x y := by
  unfold moment accepted
  apply sum_congr rfl
  intro T _
  rw [Wick.minorWeight,probe_eq _ _ _ x y hf hg,empty_trace,probMass,mul_assoc]

theorem accepted_perm (v w : Fin k → Fin (side n)) (x y : Fin k → X)
    (σ τ : Equiv.Perm (Fin k)) :
    accepted δ t U μ β i (v ∘ σ) (w ∘ τ) (x ∘ σ) (y ∘ τ) =
      accepted δ t U μ β i v w x y := by
  simp only [accepted,minor_perm]

variable {δ t U β} {ε R : ℝ}

def attenuation (p : Node n X → ℝ) (v w : Fin k → Fin (side n)) (x y : Fin k → X) :=
  ∏ j, Real.exp (p (zIndex n (w j), y j) - p (zIndex n (v j), x j))

omit [Fintype X] [AddCommGroup X] in
theorem relabel (p : Node n X → ℝ) (v w : Fin k → Fin (side n)) (x y : Fin k → X)
    (σ τ : Equiv.Perm (Fin k)) :
    attenuation p (v ∘ σ) (w ∘ τ) (x ∘ σ) (y ∘ τ) = attenuation p v w x y := by
  simp only [attenuation,← Real.exp_sum,sum_sub_distrib,Function.comp_apply]
  rw [Equiv.sum_comp τ (fun j => p (zIndex n (w j), y j)),
    Equiv.sum_comp σ (fun j => p (zIndex n (v j), x j))]

theorem sampled (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ)
    (hβ : 0 < β) (hR : 0 < R) (hc : 512*Fintype.card I*t*R ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (v w : Fin k → Fin (side n)) (x y : Fin k → X)
      (p : Node n X → ℝ), N = side n → side n = m+m →
      Function.Injective v → Function.Injective w → (∀ a b, v a ≠ w b) →
      Smooth δ p (dt N * β * U/4) R →
      accepted δ t U μ β i v w x y ≤ 2*Z δ t U μ β * 32^k * attenuation p v w x y + ε := by
  filter_upwards [minor_moment i k hs ht hU μ hβ hR hc hε] with N h n m v w x y p hn hm hv hw hd hp
  obtain ⟨σ,hσ⟩ := sort_times hv
  obtain ⟨τ,hτ⟩ := sort_times hw
  have hd' : ∀ j l, (v ∘ σ) j ≠ (w ∘ τ) l := fun _ _ => hd _ _
  obtain ⟨F,hf,hg⟩ := generated hσ.injective hτ.injective hd' (x ∘ σ) (y ∘ τ)
  rw [← accepted_perm δ t U μ β i v w x y σ τ,← accepted_eq _ _ _ _ _ _ _ _ _ _ hf hg,
    ← relabel p v w x y σ τ]
  exact h n m _ _ _ _ F p hn hm hσ hτ hd' hf hg hp

end AH.Sweep
