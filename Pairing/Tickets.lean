module

public import Pairing.Leap
import Mathlib.Tactic.Positivity

/-! # Multiplying and summing window probabilities for an arbitrary list of jumps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {T' : Record X (side n)}

variable {ρ : Type}

abbrev Tickets (D : B → Bin n) (q : ρ → Leap B J) := ∀ a, Fin (D (q a).bin).len

def moment (X I : Type) [Fintype X] [Fintype I] (D : B → Bin n) (q : ρ → Leap B J)
    (w : Tickets D q) (a : ρ) :=
  Sweep.tick (Sweep.width X I) ((D (q a).bin).stage (w a))

variable [Fintype ρ]

def likelihood (e : J ↪ X) (S : Finset (Coord n)) (D : B → Bin n) (T : Record X (side n))
    (q : ρ → Leap B J) (t β : ℝ) (h : ℕ) (w : Tickets D q) :=
  ∏ a, chooseTime T (D (q a).bin) (projected e S T) (q a).arrival (q a).departure t β h (w a)

def leapMass (D : B → Bin n) (q : ρ → Leap B J) (τ : ℝ) :=
  ∏ a, duration (D (q a).bin).indices τ

variable {q : ρ → Leap B J} {w : Tickets D q}
local notation "Π₁" => likelihood e S D T q t β h

omit [Fintype X] [AddCommGroup X]

theorem likelihood_nn : 0 ≤ Π₁ w := prod_nonneg fun _ _ => time_nn

theorem likelihood_sum : ∑ w, Π₁ w ≤ 1 := by
  unfold likelihood
  rw [← Fintype.prod_sum (κ := fun a => Fin (D (q a).bin).len)
    (f := fun a => chooseTime T (D (q a).bin) Φ (q a).arrival (q a).departure t β h)]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => time_nn) (fun _ _ => sum_chooseTime)

theorem jump_nn {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ leapMass D q τ :=
  prod_nonneg fun _ _ => by unfold duration dt; positivity

theorem likelihood_clock (hd : Layout S D) (hc : sameClock T T') :
    Π₁ w = likelihood e S D T' q t β h w :=
  prod_congr rfl fun _ _ => clock_time (hd.sub _) hc

end AH.Census.Group
