module

public import Pairing.PhotoMass
public import Pairing.WindowSize
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform quantitative bound for splitting at two time bands -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Δ" => dt (side n)

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

local notation "Ω" => rim S S' L
local notation "𝕎" => Limited δ T T' L W
local notation "𝕍" => Crop δ T T' L W S V
local notation "𝕍₂" => Crop δ T T' L W S' V'

variable {N : ℕ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

def cost (N : ℕ) (y : ℝ) := 240*(N*(6/y^99)) + 480*(N*(6/y^99))^2

theorem pay {a b k m y P R : ℝ} (hk : 0 ≤ k) (hm : |m| ≤ 2*k)
    (ht : (L:ℝ)*k ≤ 6/y^99)
    (hp : 0 ≤ P) (hp' : P ≤ N) (hr' : R ≤ 40*L)
    (ha : |a| ≤ P*(R*(3*1))) (hb : |b| ≤ P*P*(R*(3*(4*L)))) :
    |m*a + k^2*b| ≤ cost N y := by
  have hw : P*((L:ℝ)*k) ≤ N*(6/y^99) := by gcongr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k)]
  have h₁ := mul_le_mul hm ha (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (sq_nonneg k)
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ ≤ 2*k * (P*(40*L*(3*1))) + k^2 * (P*P*(40*L*(3*(4*L)))) := by gcongr
    _ = 240*(P*(L*k)) + 480*(P*(L*k))^2 := by ring
    _ ≤ cost N y := by unfold cost; gcongr

omit [Fintype I] in
theorem compare (hh : 𝕎) (ha : 𝕍) (hb : 𝕍₂) (g : sameClock T T')
    (hl : localized δ T T' (S ∪ S') P) (hp : P.card ≤ N)
    (hd : Disjoint S S') (hs : straight S) (hs' : straight S')
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hg : 𝓖) :
    |W.value t U μ β - (V.value t U μ β + V'.value t U μ β)| ≤ cost N Y := by
  obtain ⟨h₁,h₂⟩ := separated hh ha hb g hl hd
  rw [card_product,Nat.cast_mul] at h₂
  have h₃ : |2 * Δ * β * (μ+U/2)| ≤ 2*(Δ * β * t) := by
    rw [abs_mul,abs_of_nonneg (by unfold dt; positivity : 0 ≤ 2 * Δ * β)]
    exact (mul_le_mul_of_nonneg_left hμ (by unfold dt; positivity)).trans_eq (by ring)
  have h₆ : ((Ω).card:ℝ) ≤ 40*L := by exact_mod_cast rim_size hs hs' L
  let m := 2 * Δ * β * (μ+U/2)
  let k := Δ * β * t
  rw [show W.value t U μ β - (V.value t U μ β + V'.value t U μ β) =
      m * (mass W.one - mass V.one - mass V'.one) +
      k^2 * (mass W.two - mass V.two - mass V'.two) by unfold Film.value m k; ring]
  exact pay (by unfold k dt; positivity : 0 ≤ k) h₃
    (used_tick ht (dilate_spec ht hU) hg)
    (by positivity) (Nat.cast_le.mpr hp) h₆ h₁ h₂

end Photo
end AH.Census.Group
