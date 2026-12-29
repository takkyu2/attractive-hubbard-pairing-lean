module

public import Pairing.NetTicket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite translation and slope nets for every endpoint in a lifted box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {p' : I → ℝ} {T' τ : ℝ} {ξ ξ' : I → ℤ}

abbrev Nodes (I : Type) (k : ℕ) := I → Fin (2*k+1)

def approx (w : ℕ) {k : ℕ} (j : Nodes I k) (i : I) : ℤ :=
  ((j i).val - (k:ℤ))*w

variable {l k : ℕ}
theorem round_int (hw : 0 < l) {x : ℤ} (hx : |(x:ℝ)| ≤ (k:ℝ)*l) :
    ∃ j : Fin (2*k+1), |(x:ℝ) - ((j.val:ℝ)-k)*l| ≤ l := by
  let b := ⌊(x:ℝ)/l⌋
  have h : (0:ℝ) < l := by positivity
  have hl : (b:ℝ)*l ≤ x := (le_div_iff₀ h).mp (Int.floor_le _)
  have hr : (x:ℝ) < ((b:ℝ)+1)*l := (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
  have h₁ : -(k:ℝ) < b+1 := lt_of_mul_lt_mul_right
    (by rw [neg_mul]; exact (abs_le.mp hx).1.trans_lt hr) h.le
  have h₂ : (b:ℝ) ≤ k := le_of_mul_le_mul_right (hl.trans (abs_le.mp hx).2) h
  have he : -(k:ℤ) < b+1 := by exact_mod_cast h₁
  have he' : b ≤ (k:ℤ) := by exact_mod_cast h₂
  let j : Fin (2*k+1) := ⟨(b+k).toNat,by omega⟩
  refine ⟨j,?_⟩
  have hj : (j.val:ℝ)-k = b := by
    exact_mod_cast (show (j.val:ℤ)-k = b by dsimp only [j]; omega)
  rw [hj,abs_le]
  constructor <;> linarith only [h,hr,hl]

omit [Fintype I] in
theorem approximate (hw : 0 < l) (hx : ∀ i, |(ξ i:ℝ)| ≤ (k:ℝ)*l) :
    ∃ j : Nodes I k, ∀ i, |(ξ i:ℝ) - (approx l j i:ℝ)| ≤ l := by
  choose j hj using fun i => round_int hw (hx i)
  exact ⟨j,fun i => by simpa [approx] using hj i⟩

theorem node_count (I : Type) [Fintype I] (k : ℕ) : Fintype.card (Nodes I k × Nodes I k) = (2*k+1)^(2*Fintype.card I) := by
  rw [Fintype.card_prod,two_mul (Fintype.card I),pow_add]
  simp [Nodes]

theorem position_net (hw : 0 < l) (hl : (l:ℝ) ≤ Real.sqrt a)
    (hx : ∀ i, |(ξ i:ℝ)| ≤ (k:ℝ)*l) :
    ∃ j : Nodes I k, (mileage g (project g ξ - project g (approx l j)):ℝ) ≤ d₀*Real.sqrt a := by
  obtain ⟨j,hj⟩ := approximate hw hx
  exact ⟨j,(miles_project g _ _).trans ((sum_le_sum fun i _ => (hj i).trans hl).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))⟩

omit [Fintype I] in
theorem speed_net (hw : 0 < l) (hl : (l:ℝ) ≤ Real.sqrt a)
    (ht : 0 < T') (hx : ∀ i, |(ξ i:ℝ)| ≤ (k:ℝ)*l) :
    ∃ j : Nodes I k, ∀ i, 2*T'*|speed ξ T' i-speed (approx l j) T' i| ≤ Real.sqrt a := by
  obtain ⟨j,hj⟩ := approximate hw hx
  refine ⟨j,fun i => ?_⟩
  rw [← abs_of_pos (show 0 < 2*T' by positivity),← abs_mul,mul_sub,speed_mean ht,speed_mean ht]
  exact (hj i).trans hl

end AH.Census.Group.Heat.Motion
