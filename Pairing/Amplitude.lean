module

public import Pairing.RecordLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absolute first moments in terms of the one-colour trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker
namespace AH.Records
open Wire

theorem kron_trace {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A B : Coord n → Matrix ι ι ℝ) (p : Coord n → ℝ) :
    (cycleProd (fun k => p k • (A k ⊗ₖ B k))).trace =
      (∏ k, p k) * ((cycleProd A).trace * (cycleProd B).trace) := by
  simp only [cycle_trace]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Coord n) (fun _ => ι) (fun _ => ι)).symm,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change ∏ k, ((p k • (A k ⊗ₖ B k)) (f (k-1),g (k-1)) (f k,g k)) = _
  simp only [Matrix.smul_apply,smul_eq_mul,kronecker_apply,prod_mul_distrib]

variable {X I W : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n : ℕ} (r : Wire.Pins n X W) (δ : I → X) (t U μ β u : ℝ)

def scalar (R : Tape n X) (k : Coord n) :=
  if k = r.first ∨ k = r.last then (if R k = none then (1:ℝ) else 0)
  else rates (β*U/2) (β*U/2 * Fintype.card X) u (R k)

def price (R : Tape n X) := ∏ k, scalar r U β u R k

def piece (A B : Single X) (R : Tape n X) (k : Coord n) :=
  if k = r.first then A else if k = r.last then B
  else (letters (oneColor δ t (μ+U/2) β) 0 pin u (R k)).val

def amplitude (A B : Single X) (R : Tape n X) :=
  (cycleProd (piece r δ t U μ β u A B R)).trace

theorem frame_tensor (A B C D : Single X) (R : Tape n X) (k : Coord n) :
    framed r (A ⊗ₖ C) (B ⊗ₖ D) (exactStep δ t U μ β u) k (R k) =
      scalar r U β u R k •
      (piece r δ t U μ β u A B R k ⊗ₖ piece r δ t U μ β u C D R k) := by
  by_cases h : k = r.first
  · subst k
    cases ha : R r.first <;> simp [framed,piece,scalar,ha]
  by_cases l : k = r.last
  · subst k
    cases ha : R r.last <;> simp [framed,piece,scalar,ha,r.sep.symm]
  simp only [framed,scalar,piece,ite_eq_right h,ite_eq_right l,ite_eq_right (not_or.mpr ⟨h,l⟩)]
  cases R k <;> rfl

theorem aggregate_eq (A B C D : Single X) :
    aggregate r (A ⊗ₖ C) (B ⊗ₖ D) (exactStep δ t U μ β u) =
      ∑ R, |price r U β u R * (amplitude r δ t U μ β u A B R * amplitude r δ t U μ β u C D R)| := by
  unfold aggregate
  refine sum_congr rfl fun R _ => ?_
  simp_rw [frame_tensor,kron_trace]
  rfl

variable {δ t U μ β} {s D : ℝ} {v : X → ℝ} {x y : X}

def probing (hs : s ∈ Set.Icc (0:ℝ) 1) (x y : X) (i : ℕ) : Wire.Pins (i+i) X Unit :=
  cuts (sink := fun _ => x) (source := fun _ => y) hs
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _) i

def electronMoment (δ : I → X) (t U μ β : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (x y : X) (i : ℕ) :=
  let r := probing hs x y i
  let u := dt (side (i+i))
  ∑ R, |price r U β u R * (amplitude r δ t U μ β u (f x)ᵀ (f y) R *
            amplitude r δ t U μ β u 1 1 R)|

theorem first_moment (hδ : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β)
    (hc : 1024 * Fintype.card I * t ≤ U) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2) (hD : v y - v x ≤ -D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, electronMoment δ t U μ β hs x y i ≤
      64 * Z δ t U μ β * Real.exp (-(D + β*U/8 * min s (1-s))) + ε := by
  have he (u z : X) : indicator (fun _ : Unit => u) z = Wire.pin z u := by
    simp [indicator,Wire.pin,eq_comm]
  have hq (z : X) : Shift (spin z) (c false x)ᵀ (indicator (fun _ : Unit => x) z) := by
    rw [he]; simpa [sign] using (spin_c z false x).transpose
  have hq' (z : X) : Shift (spin z) (c false y) (-indicator (fun _ : Unit => y) z) := by
    rw [he]; simpa [sign] using spin_c z false y
  have hu : UnitCross (c false x)ᵀ := by
    simp only [c,Bool.false_eq_true,↓reduceIte,kron_t,transpose_one]
    exact unit_atom (f_bound x).transp (unit_bound _)
  have h := pin_imbalance hδ ht hU μ hβ hc hs (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (c_bound false x).transp (c_bound false y)
    hu (unit_atom (f_bound y) (unit_bound _)) hq hq' hv (fun _ => hD) hε
  filter_upwards [h] with i hi
  simp only [c,Bool.false_eq_true,↓reduceIte,kron_t,transpose_one,aggregate_eq,
    Fintype.card_unit,pow_one] at hi
  exact hi.trans_eq (by ring)

end AH.Records
