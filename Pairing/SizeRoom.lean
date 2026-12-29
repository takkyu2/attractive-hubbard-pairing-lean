module

public import Pairing.SizePoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform availability of midpoints for prescribed probe and background caps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "σ₀" => σ^d₁

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

local notation "k₈" => gapRadius I m σ
local notation "l₈" => ⌊σ⌋₊
local notation "b₈" => (2*k₈+1:ℕ)
local notation "N₈" => (b₈^d₁:ℕ)

structure Roomy (I : Type) [Fintype I] (k m : ℕ) (σ D H ε c : ℝ) : Prop
    extends ScaleReady I k m σ D H ε where
  room : ∀ n : ℕ, (n:ℝ) ≤ c*loadScale I m σ →
    ((n*(2*gapRadius I m σ+1)^Fintype.card I:ℕ):ℝ) ≤ min (1/2) ε * σ^Fintype.card I

theorem roomy_zone (hd : d₁ = 2 ∨ d₁ = 3) (hD : 0 ≤ D) (hH : leak I H ≤ α₀/8)
    (hε : 0 < ε) (hc : 0 ≤ c) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ σ, zone m σ → Roomy I k m σ D H ε c := by
  have hs : 0 < min (1/2) ε := lt_min (by norm_num) hε
  filter_upwards [prepare_scale hd hD hH hε k,pow_event 1 30,
    nat_event (c*29^3/(min (1/2) ε))] with j hj hl hsmall
  intro y hy
  have hh := hj y hy
  rw [one_mul] at hl
  rw [div_le_iff₀ hs,mul_comm (j:ℝ)] at hsmall
  refine ⟨hh,fun n hn => ?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans
    (hh.broad.room hd (hl.trans hy.lower) hc hs.le hsmall)

theorem roomy_scale (hd : d₁ = 2 ∨ d₁ = 3) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ D ε c : ℝ, 0 ≤ D → 0 < ε → 0 ≤ c → ∀ k,
    ∀ᶠ σ : ℝ in atTop, ∃ m, zone m σ ∧ Roomy I k m σ D H ε c := by
  obtain ⟨H,hH,ht⟩ := tube_width I
  exact ⟨H,hH,fun _ _ _ hD hε hc k => by_zone (roomy_zone hd hD ht hε hc k)⟩

variable {X : Type} [AddCommGroup X] {δ : I → X} [NeZero L] (g : Grid δ L)
    {z : X} {W : Finset X}
local notation "V₈" => (cube g l₈ z \ taboo g k₈ W)
variable (s : Roomy I k m σ D H ε c) (hw : (W.card:ℝ) ≤ c*loadScale I m σ)
include s hw

omit [NeZero L] in
theorem Roomy.midpoints (hl : 2*l₈ < L) :
    σ₀/2 ≤ ((V₈).card:ℝ) := by
  have hn : σ ≤ (((2*l₈+1:ℕ):ℝ)) := by
    push_cast
    linarith only [Nat.lt_floor_add_one σ,Nat.cast_nonneg (α := ℝ) l₈]
  have hh := pow_le_pow_left₀ s.broad.window.positive.le hn d₁
  rw [← Nat.cast_pow] at hh
  have he := hh.trans (Nat.cast_le.mpr (middle_le g (z := z) (W := W) (k := k₈) hl))
  rw [Nat.cast_add] at he
  have hp := (s.room _ hw).trans (mul_le_mul_of_nonneg_right
    (min_le_left ..) (pow_nonneg s.broad.window.positive.le _))
  linarith only [he,hp]

omit [NeZero L] [AddCommGroup X] in
theorem Roomy.defect :
    ((W.card*N₈:ℕ):ℝ)*(8/σ)^(d₁*2) ≤ ε*(8^d₁)^2/σ₀ := by
  have hs := pow_pos s.broad.window.positive d₁
  have hp := (s.room _ hw).trans (mul_le_mul_of_nonneg_right (min_le_right ..) hs.le)
  rw [pow_mul,div_pow]
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq ?_
  field_simp

end AH.Census.Group.Heat.Motion
