module

public import Pairing.LegSetup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Occupied bridge bounds with two time windows, including the open probes -/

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
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}
local notation "Δ₀" => (Option (Dir I))
local notation "f₁" => (fun j => z₀ j - x)
local notation "z₁" => (expand f₁ δ)
local notation "v₁" => (shadowWord v)
local notation "z₂" => (mirror z₁ v₁ δ (y-x))
local notation "r₁" => (4*d₀*R+1)
local notation "n₀" => (Fintype.card Δ₀:ℝ)

variable {P Q : X → X → Word B I → Prop}
local notation "leg₀" => leg δ u
local notation "price₀" => (8/σ)^d₁
local notation "min₀" => tubeMass I D/σ^d₁
variable {k l : ℕ} {η : ℝ}

variable {C J' : Type} [Fintype C] [Fintype J']
    (z' : J' → X) (v' : J' → Word C I) {d' : C → ℕ} {u' : C → ℝ}
    {P' : X → X → Word C I → Prop} {b' c'' e f : X} {W : Finset X}
local notation "P₆" => admit z₀ v δ A d u a R σ H D
local notation "P₇" => admit z' v' δ A d' u' a R σ H D
local notation "f₆" => arrival z₀ v δ
local notation "f₇" => arrival z' v' δ
local notation "K₆" => leg δ u P₆
local notation "K₇" => leg δ u' P₇
local notation "F₆" => leg δ u P
local notation "F₇" => leg δ u' P'
local notation "M₆" => Crowd g z₀ v A d u a R σ q η E Z b c'
local notation "M₇" => Crowd g z' v' A d' u' a R σ q η E Z b' c''
local notation "W₉" => (cube g l z \ taboo g k W)

omit [Fintype J] in
theorem away_of_outside (hx : x ∉ taboo g k W)
    (hm : ∀ j, z₀ j ∈ W) : away g z₀ k x :=
  fun j => outside_taboo g hx (hm j)

theorem leg_imp (hu : ∀ b, 0 ≤ u b) (h : ∀ w, P x y w → Q x y w) :
    leg₀ P x y ≤ leg₀ Q x y :=
  restricted_le (fun _ => zero_le_one) hu fun w hw => ⟨h w hw.1,hw.2⟩

omit [NeZero L] [Fintype I] in
theorem inBox.flip (h : inBox g D (x-y)) : inBox g D (y-x) := by
  simpa using h.neg g

variable [Nonempty I] [Fintype X]
    (s : Timetable I L A d u a R σ H D q η)
    (s' : Timetable I L A d' u' a R σ H D q η)
include s s'

theorem open_pair (h : M₆) (h' : M₇)
    (hr : r₁ ≤ k) (hz : D*σ ≤ Z+1)
    (hx : inBox g Z (b-x)) (hy : inBox g Z (c''-y))
    (he : inBox g Z (c'-e)) (hf : inBox g Z (b'-f))
    (hxe : inBox g (D*σ) (e-x)) (hfy : inBox g (D*σ) (y-f))
    (hi : away g z₀ k x) (hj : away g f₇ k y)
    (hi' : away g f₆ k e) (hj' : away g z' k f) :
    (min₀)^2 ≤ broken K₆ K₇ x y e f ∧ broken K₆ K₇ x y e f ≤ price₀^2 := by
  have h₁ := Timetable.floor g z₀ v s h hr hz hx he hxe hi hi'
  have h₂ := Timetable.floor g z' v' s' h' hr hz hf hy hfy hj' hj
  exact ⟨broken_floor (div_nonneg (tube_pos I D).le (pow_nonneg s.pos.le _)) h₁ h₂,
    broken_cap (Timetable.kernel g s _).toSmooth (Timetable.kernel g s' _).toSmooth⟩

theorem closed_pair (h : M₆) (h' : M₇)
    (hr : r₁ ≤ k) (hz : D*σ ≤ Z+1)
    (hx : inBox g Z (b-x)) (hy : inBox g Z (c''-y))
    (hc : inBox g (Z-l) (c'-z)) (hb : inBox g (Z-l) (b'-z))
    (hxz : inBox g (D*σ-l) (z-x)) (hzy : inBox g (D*σ-l) (y-z))
    (hi : away g z₀ k x) (hj : away g f₇ k y)
    (he : ∀ j, f₆ j ∈ W) (hf : ∀ j, z' j ∈ W)
    (hp : ∀ w ∉ taboo g k W, ∀ r, P₆ x w r → P x w r)
    (hp' : ∀ w ∉ taboo g k W, ∀ r, P₇ w y r → P' w y r) :
    (cube g l z \ taboo g k W).card*(min₀)^2 ≤ joined F₆ F₇ x y ∧ joined F₆ F₇ x y ≤ price₀ := by
  have t := Timetable.kernel g s P
  have t' := Timetable.kernel g s' P'
  refine ⟨joined_floor t.toSmooth t'.toSmooth
    (div_nonneg (tube_pos I D).le (pow_nonneg s.pos.le _)) _ ?_,
    joined_cap t t'.toSmooth⟩
  intro w hw
  obtain ⟨hw₀,hw₁⟩ := mem_sdiff.mp hw
  have hw₂ := (mem_cube g).mp hw₀
  have hw₃ := inBox.flip g hw₂
  have hz₁ := inBox.join g hc hw₃ (sub_add_cancel ..).le
  have hz₂ := inBox.join g hb hw₃ (sub_add_cancel ..).le
  have hzw : inBox g (D*σ) (w-x) := inBox.join g hw₂ hxz (by rw [add_comm,sub_add_cancel])
  have hwy := inBox.join g hzy hw₃ (sub_add_cancel ..).le
  have h₁ := Timetable.floor g z₀ v s h hr hz hx hz₁ hzw hi (away_of_outside g _ hw₁ he)
  have h₂ := Timetable.floor g z' v' s' h' hr hz hz₂ hy hwy (away_of_outside g _ hw₁ hf) hj
  exact ⟨h₁.trans (leg_imp s.nonneg (hp w hw₁)),h₂.trans (leg_imp s'.nonneg (hp' w hw₁))⟩

end AH.Census.Group.Heat.Motion
