module

public import Pairing.FaceSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Electronic control of the observed bit count without assumptions on inverses -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}
local notation "j₃" => (Fintype.card J:ℝ)
local notation "d₃" => (Fintype.card I:ℝ)

open Sweep.Panel
variable [Nonempty J] (i : I) (P : Bits J → Prop) {p : ℝ}
local notation "Z₀" => Z δ t U μ β

theorem transfer (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hu : 0 < u)
    (hc : 2048*d₃^2*jumpFactor u*t ≤ U)
    (h₀ : Real.exp (-j₃) ≤ p)
    (hp : Swarm.prob (H δ t U μ) β (duplex (pull e P)) ≤ p)
    (hm : ∀ x y, Q x → ¬P y → u*j₃ ≤ ((misses x y).card:ℝ)) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (b : Bin n) (E : Finset (Record X (side n))),
      N = side n → side n = m+m → 0 < b.len →
      duration b.indices (β*scale t U) ≤ readDelay d₃ u →
      (∀ T ∈ E, ∃ x, stamps b (readout (shown e b.indices) T) x ∧ Q x) →
      ∑ T ∈ E, original δ t U μ β i T ≤ 8*Z₀*p := by
  have hz := Z_pos δ t U μ β
  have he : 0 < Z₀*p/2 := half_pos (mul_pos hz ((Real.exp_pos _).trans_le h₀))
  filter_upwards [Records.mass_nonneg X hU.le hβ.le,upper δ t U μ β i (pull e P) he,
    on_paths e (fun x => ¬P x) i hs ht hU hμ hβ (factor_one hu) hc he]
    with N hN h₁ h₂ n m b E hn hn' hb htime h
  subst N
  have hq := h₂ n m (b.cut 0) b.indices (Real.exp (-(30*j₃))) (flagged b Q) rfl hn'
    (incoming hb) (Real.exp_pos _).le (flagged_nn Q b) (flagged_le Q b)
    (fun _ _ => marked e Q hu hm)
  refine (sum_pair e Q i P hN h).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (h₁ n (b.cut 0) rfl) hq)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hh := (bill (Nat.cast_nonneg _) htime (border_two b)).trans h₀
  linarith only [mul_le_mul_of_nonneg_left hp hz.le,mul_le_mul_of_nonneg_left hh hz.le]

end AH.Census.Face
