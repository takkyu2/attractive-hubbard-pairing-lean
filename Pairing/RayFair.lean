module

public import Pairing.CubeFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-slot averaging on a finite family of different alphabets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

def fair (Ω : Type) [Fintype Ω] [Nonempty Ω] : Mean Ω where
  apply f := (∑ o, f o) / (Fintype.card Ω:ℝ)
  const a := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  add f g := by rw [sum_add_distrib,add_div]
  scale a f := by rw [← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

variable {I : Type} [DecidableEq I] [Fintype I] {Y : I → Type}
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

abbrev Draw (Y : I → Type) := (i : I) → Y i

def replaceAt (p : I) (z : Draw Y × Y p) := (update z.1 p z.2,z.1 p)

omit [Fintype I] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
theorem involution (p : I) : Involutive (replaceAt (Y := Y) p) := by
  rintro ⟨o,x⟩
  simp [replaceAt]

theorem average_slot (p : I) (F : Draw Y → ℝ) :
    (Fintype.card (Y p):ℝ) * fair (Draw Y) F =
      fair (Draw Y) (fun o => ∑ x : Y p, F (update o p x)) := by
  have he := Fintype.sum_bijective (replaceAt (Y := Y) p) (involution p).bijective
    (fun z => F (update z.1 p z.2)) (fun z => F z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change _ * ((∑ o, F o) / _) = (∑ o : Draw Y, ∑ x, F (update o p x)) / _
  rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,mul_div_assoc]

theorem slot_bound (p : I) {F V : Draw Y → ℝ} (hp : ∀ o, 0 ≤ V o)
    (hu : ∀ o x, V (update o p x) = V o)
    (hb : ∀ o, ∑ x : Y p, F (update o p x) ≤ c) :
    fair (Draw Y) (fun o => V o * F o) ≤ (1/(Fintype.card (Y p):ℝ)) * (c * fair (Draw Y) V) := by
  rw [one_div,le_inv_mul_iff₀ (by positivity),average_slot,← Mean.scale]
  refine Mean.mono _ fun o => ?_
  simp only [hu,← mul_sum,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb o) (hp o)

end AH.Cubic.RayPath
