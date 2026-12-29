module

public import Pairing.SpatialGauge
public import Pairing.MeshAccess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial weighting uses only a factor two in the base of the boundary profile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

local notation "Γ" => spatial g i
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "W₀" => envelope (length (m := m) g) b
local notation "W₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}
variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
  {e : Ω → Label m X} {x y : Label m X}
  {j h : κ → Point X I (side n)}
local notation "L₀" => leftAt δ t β k T j e
local notation "R₀" => rightAt δ t β k T h e
omit [AddCommGroup X] in
theorem edge_site {f : Index X I → X} (h : edgeMeasure f t β k T x u ≠ 0) :
    u.2 = x.2 := by
  unfold edgeMeasure at h
  split at h
  · rename_i he
    obtain ⟨l,w,_,_,rfl,he⟩ := he
    exact he
  contradiction

omit [Fintype X] in
theorem halve (hb : 0 < b) (x y : Label m X) :
    W₀ x y * (2:ℝ)^separation g x.2 y.2 ≤ W₁ x y := by
  change rate b (length g x y)*_ ≤ rate (b/2) (length g x y)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show separation g x.2 y.2 ≤ length g x y from Nat.le_add_right _ _))
    (rate_pos hb _).le).trans_eq ?_
  rw [rate,rate,div_pow]
  field_simp

theorem lifted_tension (f d : Index X I → X)
    (x y : Label m X) :
    tension (edgeMeasure f t β k T y) (edgeMeasure d t β k T x) Q₀ =
      tension (edgeMeasure f t β k T y) (edgeMeasure d t β k T x)
        ((M₀)⁻¹.map abs) * (2:ℝ)^separation g x.2 y.2 := by
  rw [tension,tension,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : edgeMeasure f t β k T y a = 0
  · rw [ha,zero_mul,zero_mul,zero_mul]
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : edgeMeasure d t β k T x w = 0
  · rw [hw,zero_mul,zero_mul,zero_mul]
  rw [mul_assoc]
  simp only [Flux.Gauge.lift,Matrix.of_apply,spatial,Matrix.map_apply,edge_site hw,edge_site ha]

structure InverseBound (g : Grid δ (side l)) (t U μ β b : ℝ) (i : I)
    (k : ℕ) (T : Record X (side n)) (H : ℝ) (valid : Label m X → Prop) : Prop where
  invertible : (spacetime δ t U μ β i T).det ≠ 0
  bound : ∀ x y, valid x ∨ valid y →
    ∀ f h : Index X I → X, (f = head δ ∨ f = tail δ) → (h = head δ ∨ h = tail δ) →
    tension (edgeMeasure f t β k T y) (edgeMeasure h t β k T x)
      ((spacetime δ t U μ β i T)⁻¹.map abs) ≤ H * rate b (length g x y)
  nonneg : 0 ≤ H

theorem Observed.asBound (hv : Observed g t U μ β b i m k T) :
    InverseBound g t U μ β b i k T (expense t β b m)
      (fun x => ¬hidden g (markers g t U μ β b i m k T) x) :=
  ⟨hv.1,hv.2,by unfold expense; positivity⟩

theorem InverseBound.lifted (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (hb : 0 < b) (x y : Label m X)
    (hx : valid₀ x ∨
      valid₀ y)
    (f d : Index X I → X) (hf : f = head δ ∨ f = tail δ) (hd : d = head δ ∨ d = tail δ) :
    tension (edgeMeasure f t β k T y) (edgeMeasure d t β k T x) Q₀ ≤ A₉ * W₁ x y := by
  rw [lifted_tension g]
  refine (mul_le_mul_of_nonneg_right (hv.2 x y hx f d hf hd) (by positivity :
    0 ≤ (2:ℝ)^separation g x.2 y.2)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (halve g hb x y) hv.nonneg

omit [Fintype Ω] in
theorem InverseBound.travel_access (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (ht : 0 < t) (hβ : 0 < β) (hb : 0 < b)
    (hj : Function.Injective j) (hh : Function.Injective h)
    (hx : ∀ z, valid₀ (e z)) :
    Access (Matrix.submatrix W₁ e e) L₀ R₀ (Matrix.submatrix Q₀ h j) A₉ := by
  exact access_restrict (l := fun z => edgeMeasure (tail δ) t β k T (e z))
    (r := fun z => edgeMeasure (head δ) t β k T (e z)) hj hh
    (fun z => (edgeMeasure_contact ht hβ _ _).nn) (fun z => (edgeMeasure_contact ht hβ _ _).nn)
    ((Γ).lift_nn Prod.snd Prod.snd (M₀)⁻¹) hv.nonneg
    (fun x y => hv.lifted g hb (e x) (e y) (.inl (hx x)) _ _ (.inr rfl) (.inl rfl))

omit [Fintype κ] in
theorem lifted_coat {a : ℝ} {M : SqR κ}
    (ht : 0 < t) (hβ : 0 < β) (hb : 0 < b) (ha : 0 ≤ a)
    (hh : Controls M (coat L₀ (Matrix.submatrix W₀ e e) R₀ a)) :
    Controls ((Γ).lift (Prod.snd ∘ j) (Prod.snd ∘ h) M)
      (coat L₀ (Matrix.submatrix W₁ e e) R₀ a) := by
  apply ((Γ).lift_nn (Prod.snd ∘ j) (Prod.snd ∘ h) M).mono
  intro u v
  refine (mul_le_mul_of_nonneg_right (hh u v) ((Γ).pos (j u).2 (h v).2)).trans ?_
  simp only [coat,Matrix.smul_apply,smul_eq_mul,spatial,Matrix.mul_apply,Matrix.submatrix_apply]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Finset.sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : L₀ u x = 0
  · simp [hx]
  by_cases hy : R₀ y v = 0
  · simp [hy]
  have h₁ : (j u).2 = (e x).2 := edge_site (f := tail δ) (t := t) (β := β) (k := k)
    (T := T) hx
  have h₂ : (h v).2 = (e y).2 := edge_site (f := head δ) (t := t) (β := β) (k := k)
    (T := T) hy
  rw [h₁,h₂,mul_right_comm,mul_assoc (L₀ u x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (halve g hb _ _)
    ((edgeMeasure_contact (R := T) (k := k) ht hβ (tail δ) (e x)).nn (j u)))
    ((edgeMeasure_contact (R := T) (k := k) ht hβ (head δ) (e y)).nn (h v))

end AH.Sweep.Beacon
