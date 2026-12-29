module

public import Pairing.Binned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both colors on the observed patch, with the physical occupation exponent -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

def weight [Fintype σ] (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (a : I) :=
  (pulled (lines δ t U μ β T) A (spacetime δ t U μ β a T)).det^2

def movesLog [Fintype σ] (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) :=
  ∑ z, Real.log ((pieces (lines δ t U μ β T) A z).volume^2)

theorem from_direct [Fintype σ] {ε η z : ℝ} {a : I} (hh : direct δ t U μ β T A a ε)
    (hv : |2 * mainCost δ t U μ β T A - z| ≤ η) :
    0 < weight δ t U μ β T A a ∧
      |Real.log (weight δ t U μ β T A a) - movesLog δ t U μ β T A - z| ≤ 2*ε+η := by
  refine ⟨sq_pos_of_ne_zero hh.1,?_⟩
  let d := (pulled Λ A (spacetime δ t U μ β a T)).det
  let k := ∑ s, Real.log (P s).volume
  let m := mainCost δ t U μ β T A
  have he : movesLog δ t U μ β T A = 2*k := by
    simp only [movesLog,Real.log_pow,Nat.cast_ofNat,k,mul_sum]
  rw [he,weight,Real.log_pow,Nat.cast_ofNat]
  change |2*Real.log d - 2*k - z| ≤ _
  rw [show 2*Real.log d - 2*k - z = 2*(Real.log d-k-m) + (2*m-z) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ hv)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hh.2 (by norm_num)

end AH.Sweep.Panel

namespace AH.Census.Group
open Records Sweep.Panel
variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
variable [Fintype J] [Fintype B] {ν E D₀ : ℝ} {M : ℕ}
local notation "𝒜" => display e I F c S D T L
local notation "Φ" => projected e S T
local notation "d₀" => Fintype.card I
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)

def gasError (d M K : ℕ) (E η y x : ℝ) :=
  2*(accuracy d K M E y + M * E * degree d * x) + binError d M K E η

def priced (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (t U β ν ε : ℝ) (a : I) :=
  let A := display e I F c S D T L
  let μ := chem (Fintype.card I) t U ν
  0 < Sweep.Panel.weight δ t U μ β T A a ∧
    ∀ u : B → Bits J, (∀ i, readsWhenStill F c (D i) (projected e S T) (u i)) →
      |Real.log (Sweep.Panel.weight δ t U μ β T A a) - movesLog δ t U μ β T A -
        binned e δ F c D u ν (β*scale t U)| ≤ ε

theorem Prepared.gas_bound (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
    (hη : 0 < η) (he : η ≤ 1/2) (hw : Group.width F M) (hd : Simple δ)
    (hf : Fine D₀ η Y) (hy : 48*degree d₀ ≤ Y) (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hp : fills S D) (hs : ∀ i, Straight (D i)) (hE : 0 ≤ E) (hS : duration S τ₀ ≤ E)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*E)
    {ε : ℝ} (hε : gasError d₀ M K E η Y (dt (side n)*(β*U/2)) ≤ ε) (a : I) :
    priced e δ F c S D T L t U β ν ε a := by
  have hq : Scan e δ F c S D T K L h := ⟨hd,hp.1,g.clean.read⟩
  have hd' := hq.direct ht hU hβ hn hv rfl hy hw hS hg g.loss hη he a
  refine ⟨sq_pos_of_ne_zero hd'.1,fun u hu => ?_⟩
  exact (from_direct hd' (g.binned_bound ht hU hβ hn hv hη he hw hd hf hg hp hs
    hE hS hl hc u hu)).2.trans hε

end AH.Census.Group
