module

public import Pairing.Incident
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-! # Transfer of a single electron costs one endpoint of odd parity -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace
variable {X I : Type} [Fintype X]

theorem hop_target {x y : X} (s : Bool) (h : x ≠ y) :
    num s x * hop s x y = hop s x y ∧ hop s x y * num s x = 0 := by
  have h₁ := congrArg Matrix.transpose (c_n s x)
  rw [transpose_mul, (num_symm _ _).eq] at h₁
  have h₂ := congrArg Matrix.transpose (n_c s x)
  rw [transpose_mul, (num_symm _ _).eq, transpose_zero] at h₂
  constructor
  · rw [hop,← mul_assoc,h₁]
  rw [hop,mul_assoc,← commute_n_c (s:=s) (x:=x) (r:=s) (y:=y) (by simp [Ne.symm h]),
    ← mul_assoc,h₂,zero_mul]

theorem mismatch_expand (s : Bool) (x : X) :
    mismatch x = num s x + num (!s) x - (num s x * num (!s) x + num s x * num (!s) x) := by
  have h : mismatch x = sing s x + sing (!s) x := by
    cases s
    · rfl
    · exact add_comm _ _
  rw [h,sing,sing,Bool.not_not, Matrix.mul_sub,Matrix.mul_sub,mul_one,mul_one,
    commute_n (!s) s]
  abel

theorem hop_split {x y : X} (s : Bool) (h : x ≠ y) :
    mismatch x * hop s x y + hop s x y * mismatch x = hop s x y := by
  have he := commute_hop (s := !s) (r := s) (z := x) (x := x) (y := y) (by simp) (by simp)
  obtain ⟨hu,hz⟩ := hop_target s h
  rw [mismatch_expand s x]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,hu,hz,
    mul_assoc (num s x) (num (!s) x), he, ← mul_assoc (hop s x y) (num s x),zero_mul,
    ← mul_assoc (num s x) (hop s x y)]
  abel

theorem ev_hop {A : Op X} (ha : A.IsSymm) (β : ℝ) {r : ℝ} {x y : X} (s : Bool)
    (h : x ≠ y) (hr : 0 ≤ r) (he : ev A β (mismatch x) ≤ r^2) :
    |ev A β (hop s x y)| ≤ 2*r := by
  have hs (B : Op X) (hb : Bound B 1) : |ev A β (mismatch x * B)| ≤ r := by
    have e := ev_CS ha β (mismatch x) B
    rw [mismatch_t,mismatch_sq] at e
    have he₀ := ev_square ha β (mismatch x)
    rw [mismatch_t,mismatch_sq] at he₀
    apply le_of_sq_le_sq _ hr
    rw [sq_abs]
    apply e.trans
    exact (mul_le_of_le_one_right he₀ (by simpa using ev_square_bound ha hb zero_le_one β)).trans he
  have he' : ev A β (hop s x y) = ev A β (mismatch x * hop s x y) +
      ev A β (mismatch x * hop s y x) := by
    conv_lhs => rw [← hop_split s h,ev_add]
    rw [← ev_t ha β (hop s x y * mismatch x), transpose_mul,mismatch_t,hop_t]
  rw [he', two_mul]
  exact (abs_add_le ..).trans (add_le_add (hs _ (hop_bound ..)) (hs _ (hop_bound ..)))

variable [AddCommGroup X] [Fintype I] (δ : I → X)
variable {t U μ β : ℝ} {w : Arc X I → ℝ}

/-- An explicit one-site amplitude bound with no inverse-temperature ceiling. -/
def defectRadius (d : ℕ) (t U β : ℝ) := 2*Real.exp (-(β*U/8)) + 192*d*t/U

theorem radius_nn (d : ℕ) (ht : 0 ≤ t) (hU : 0 ≤ U) (β : ℝ) :
    0 ≤ defectRadius d t U β := by unfold defectRadius; positivity

theorem density_mismatch (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hs : ∀ a, w (rev a) = w a) (hw : ∀ a, |w a| ≤ 2) (x : X) :
    ev (electric δ t U μ w) β (mismatch x) ≤ (defectRadius (Fintype.card I) t U β)^2 := by
  rw [mismatch,ev_add]
  refine (add_le_add (lower_thermal δ t U μ ht hU hμ hβ hs hw false x)
    (lower_thermal δ t U μ ht hU hμ hβ hs hw true x)).trans ?_
  have e : Real.exp (-(β*U/4)) = (Real.exp (-(β*U/8)))^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [e, defectRadius]
  have h : 0 ≤ (Fintype.card I:ℝ)*t/U := by positivity
  have hu : 32*(Fintype.card I:ℝ)*t/U = 32*((Fintype.card I:ℝ)*t/U) := by ring
  have hv : 192*(Fintype.card I:ℝ)*t/U = 192*((Fintype.card I:ℝ)*t/U) := by ring
  rw [hu,hv]
  nlinarith only [sq_nonneg (Real.exp (-(β*U/8))), sq_nonneg ((Fintype.card I:ℝ)*t/U),
    mul_nonneg (Real.exp_pos (-(β*U/8))).le h]

theorem hop_thermal (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hs : ∀ a, w (rev a) = w a) (hw : ∀ a, |w a| ≤ 2) (s : Bool) {x y : X}
    (h : x ≠ y) :
    |ev (electric δ t U μ w) β (hop s x y)| ≤ 2*defectRadius (Fintype.card I) t U β :=
  ev_hop (electric_symm δ t U μ hs) β s h (radius_nn _ ht hU.le _)
    (density_mismatch δ ht hU hμ hβ hs hw x)

theorem bond_thermal (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hs : ∀ a, w (rev a) = w a) (hw : ∀ a, |w a| ≤ 2) (a : Arc X I)
    (h : dst δ a ≠ src δ a) :
    |ev (electric δ t U μ w) β (bond δ a)| ≤ 4*defectRadius (Fintype.card I) t U β := by
  rw [bond,ev_add]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add (hop_thermal δ ht hU hμ hβ hs hw false h)
    (hop_thermal δ ht hU hμ hβ hs hw true h)).trans_eq (by ring)

theorem radius_cost (d : ℕ) (ht : 0 ≤ t) (hU : 0 < U) (_hβ : 0 < β) :
    β*t*(4*defectRadius d t U β) ≤ 64*t/U + 384*d*β*scale t U := by
  have h : β*U/8 ≤ Real.exp (β*U/8) := by linarith [Real.add_one_le_exp (β*U/8)]
  have hu : (β*U/8)*Real.exp (-(β*U/8)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ 64*t/U by positivity)
  unfold defectRadius scale
  field_simp at he ⊢
  linarith only [he]

end AH
