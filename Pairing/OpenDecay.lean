module

public import Pairing.ScanEstimate
public import Pairing.TileRadius
import Mathlib.Tactic.Positivity

/-! # Exponential decay in the lattice distance and in active time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {s d : Strip X I N} {u v : Node X I N} {p q : Bool}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T


def elapsed (a b : ℕ) := (a - b)+(b - a)

theorem elapsed_self (a : ℕ) : elapsed a a = 0 := by simp [elapsed]

def radius (I : Type) [Fintype I] (T : Record X N) (L : ℕ) (f : X → ℕ)
    (z u : Node X I N) := max (f u.2) (elapsed (age I T u) (age I T z) / (8*L+1))

variable {L : ℕ} {f : X → ℕ}

theorem close.radius_le (hc : close δ T L u v)
    (hf : ∀ x y, neighbors δ x y → f x ≤ f y+1)
    (z : Node X I N) :
    radius I T L f z u ≤ radius I T L f z v + 1 := by
  have h₁ := hf _ _ hc.1
  have h₂ : elapsed (age I T u) (age I T z) ≤ elapsed (age I T v) (age I T z) + (8*L+1) := by
    obtain ⟨_,hu,hv⟩ := hc
    unfold elapsed
    omega
  have hh := Nat.div_le_div_right (c := 8*L+1) h₂
  rw [Nat.add_div_right _ (by omega)] at hh
  unfold radius
  omega

theorem power_weight {σ : Type} {A : σ → Placed (Depth N (width X I)) X}
    {r b : ℝ} (hh : Tiled ℛ Λ A)
    (hr : ∀ s, Piece.regular r (pieces Λ A s))
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hb : 1 ≤ b) (hf : ∀ x y, neighbors δ x y → f x ≤ f y+1)
    (z : Node X I N) :
    Moderate δ T t U μ β A (fun w => b ^ radius I T L f z w) b := by
  have he (u v) (hc : close δ T L u v) :
      b ^ radius I T L f z u ≤ b * b ^ radius I T L f z v := by
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ hb (hc.radius_le hf z)
  refine ⟨fun _ => by positivity,fun s i j => he _ _ ?_,fun _ _ h => he _ _ (near_pulse h)⟩
  exact near_tile (hh.valid s) (hr s) (hl s) i j

variable {σ : Type} [LinearOrder σ] [Fintype σ] {A : σ → Placed (Depth N (width X I)) X}

def shielded (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (L : ℕ) (a : I) :=
  let H := lines δ t U μ β T
  let d := Census.Group.dilate t U
  ∀ i j : Labels H A, ∀ f : X → ℕ, (∀ x y, neighbors δ x y → f x ≤ f y+1) →
    f (origin H A j).2 = 0 →
    |(pulled H A (spacetime δ t U μ β a T))⁻¹ i j| *
        (d^10)^radius I T L f (origin H A j) (position H A i) ≤ 2 * d^163

open Census Census.Group
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

theorem localization {L h : ℕ} {ν : ℝ} (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hr : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (pieces Λ A z))
    (a : I) : shielded δ t U μ β T A L a := by
  intro i j f hf hz
  have hu := (small_parameters ht hU (dilate_spec ht hU) hn hv hd).2.1
  have hw := power_weight hh (hr hu) hl (one_le_pow₀ (n := 10) hg.wide) hf (origin Λ A j)
  have hb := Panel.inverse hh hd' hi ht hU hβ hn hv hμ hd hg hl hr hw a i j
  have he' : radius I T L f (origin Λ A j) (origin Λ A j) = 0 := by
    simp only [radius,hz,elapsed_self,Nat.zero_div,max_self]
  rw [he',pow_zero,mul_one] at hb
  exact hb

end AH.Sweep.Panel

open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

open Wick.Clock.ArrayCore

variable [Fintype B] (g : Scan e δ F c S D T K L h)
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "ΠD" => pieces Λ 𝒜

local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

variable {ν E : ℝ} {M : ℕ}

include g

set_option maxHeartbeats 800000 in
theorem Scan.inverse_decay (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2)
    (a : I) : shielded δ t U μ β T 𝒜 L a :=
  localization g.tiled g.simple g.isolated ht hU hβ hn hv hμ hd hg g.tile_size
    (g.regular ht hU hβ hg hl hη he) a

end AH.Census.Group
