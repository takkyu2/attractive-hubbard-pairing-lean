module

public import Pairing.LegTrim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform direction and duration tests before choosing the mesh -/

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
local notation "Θ" => ∑ b, u b
local notation "p₀" => speed ξ Θ

structure Bench (I : Type) [Fintype I] (A : Gauge) (M a R σ H D q : ℝ) : Prop where
  dim : Fintype.card I = 2 ∨ Fintype.card I = 3
  size : 1 ≤ σ
  nonneg : 0 ≤ D
  slow : D ≤ slowness I * σ
  tube : leak I H ≤ floorMass I/8
  initial : 4 ≤ a
  time : a ≤ σ^2
  rate : 0 ≤ q
  rate_le : q ≤ 1
  center : a*D ≤ R*σ
  block : 4*σ^2 < (A.n:ℝ)
  hops : 0 ≤ A.hops
  pos : 0 ≤ A.K
  count : 0 < A.m
  unit : ∀ j, 1 ≤ A.h j
  gap : ∀ j, 2*A.h j ≤ A.h (j+1)
  fit : ∀ j < 2*A.m, A.h j ≤ M ∧ 8*A.K+1+1 ≤ slowness I * A.h j
  level : 0 ≤ M
  short : 2*M ≤ σ
  tilt : 2*M*D ≤ σ

variable (h : Bench I A M a R σ H D q)
include h

theorem Bench.pos_scale : 0 < σ := zero_lt_one.trans_le h.size

theorem Bench.drift (ht : 2*σ^2 ≤ T) (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) (i : I) :
    |speed ξ T i| ≤ 1/2 :=
  speed_small h.pos_scale ht (fun j => (hx j).trans
    ((mul_le_mul_of_nonneg_right h.slow h.pos_scale.le).trans_eq (by ring))) i

theorem Bench.ratio (ht : 2*σ^2 ≤ T) (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) (i : I) :
    |speed ξ T i| ≤ D/(4*σ) := by
  simpa using speed_close (p := 0) (D := D) h.pos_scale ht (v := ξ) (by simpa using hx) i

theorem Bench.stable (ht : 2*σ^2 ≤ T) (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) (i : I) :
    8*M*|speed ξ T i| ≤ 1 := by
  have := h.level
  have := h.pos_scale
  apply (mul_le_mul_of_nonneg_left (h.ratio ht hx i) (show 0 ≤ 8*M by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h.tilt]

theorem Bench.centered (ht : 2*σ^2 ≤ T) (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) (i : I) :
    2*a*|speed ξ T i| ≤ R := by
  have ha : 0 ≤ a := by linarith only [h.initial]
  have := h.pos_scale
  apply (mul_le_mul_of_nonneg_left (h.ratio ht hx i) (show 0 ≤ 2*a by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h.center,mul_nonneg ha h.nonneg]

theorem Bench.durations (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) :
    Feasible u p₀ A := by
  refine ⟨ht'.trans_lt h.block,h.hops,h.unit,h.gap,h.pos,?_⟩
  intro j hj i
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.fit j hj).1
    (show 0 ≤ (8:ℝ) by norm_num)) (abs_nonneg _)).trans (h.stable ht hx i)

theorem Bench.supply (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ)
    (hm : mesh I u ≤ α₀/(4*σ^d₁)) (hx : ∀ i, |(ξ i:ℝ)| ≤ D*σ) :
    permitted u p₀ L A := by
  rcases h.dim with h₂|h₃
  · have hh : 0 < M := lt_of_lt_of_le (zero_lt_one.trans_le (h.unit 0))
      (h.fit 0 (by have := h.count; omega)).1
    have hM : M ≤ σ := by linarith only [h.short,hh]
    refine Or.inr ⟨M,h₂,hM.trans hL,?_,h.stable ht hx,?_,h.count,h.unit,h.gap,h.fit⟩
    · exact hm.trans (div_le_div_of_nonneg_left (floor_pos I).le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hM _) (by norm_num)))
    have he := pow_le_pow_left₀ (by positivity) h.short 2
    linarith only [he,ht]
  exact Or.inl h₃

end AH.Census.Group.Heat.Motion
