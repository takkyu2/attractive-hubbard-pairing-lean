module

public import Pairing.CubeTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the current and rarity parameters in the direction required by the estimates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

variable [Fintype I] {K : ℕ} {Z₀ : Ω → Finset I} {W₀ : Ω → Finset E}
  {c₁ c₂ : ℝ}

variable {α H₀ B₀ : ℝ} {k : ℕ} {H : Mass Ω} {Λ : Type} {π : Mean Λ}
  {T : Λ → Map n u v a b}

structure Settings (α : ℝ) (d : ℕ) (q δ ε : ℝ) (k : ℕ) : Prop where
  window : Tie.Window 2 k δ
  rare : 0 < q
  bound : q ≤ 1
  gain : 0 ≤ ε
  small : ε ≤ 1
  reject : growth*(2*q) ≤ 1/16
  spend : choices*(stake d δ*(2*q)) ≤ ε/4
  budget : 2*ε+3*δ*d ≤ α

theorem settings (hα : 0 < α) (d : ℕ) :
    ∃ q δ ε k, Settings α d q δ ε k := by
  let ε := min 1 (α/4)
  have he : 0 < ε := by unfold ε; positivity
  let δ := α / (6*((d:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  let D := (growth:ℝ) + choices*stake d δ + 1
  have hg := stake_ge d hd.le
  have hp : 0 < stake d δ := zero_lt_one.trans_le hg
  have hp' : 0 < D := by unfold D; positivity
  let q := min 1 (ε/(32*D))
  have hq : 0 < q := by unfold q; positivity
  have hh : q*(32*D) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h₁ : ε ≤ 1 := min_le_left ..
  have h₂ : 2*ε+3*δ*d ≤ α := by
    have hf : δ*(6*((d:ℝ)+1)) = α := div_mul_cancel₀ _ (by positivity)
    linarith [show ε ≤ α/4 from min_le_right ..]
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ)
  have hk' := (div_lt_iff₀ hd).mp hk
  have hk₀ : 0 < k := by
    exact Nat.cast_pos.mp ((by positivity : 0 < 8/δ).trans hk)
  refine ⟨q,δ,ε,k,⟨hk₀,by push_cast; linarith,hd⟩,hq,min_le_left ..,he.le,h₁,?_,?_,h₂⟩
  · have h₀ : (growth:ℝ) ≤ D := by
      unfold D
      linarith [mul_nonneg (Nat.cast_nonneg choices (α := ℝ)) hp.le]
    linarith [mul_le_mul_of_nonneg_left h₀ hq.le]
  have h₀ : choices*stake d δ ≤ D := by unfold D; linarith [(Nat.cast_nonneg growth (α := ℝ))]
  linarith [mul_le_mul_of_nonneg_left h₀ hq.le]

structure Expedition (π : Mean Λ) (T : Λ → Map n u v a b) (α B₀ : ℝ) : Prop where
  slope : ∀ i, Slope (T i)
  lower : ∀ i, Lower (T i).loc
  price : π (fun i => π (fun j => Real.exp (α*closeSum (projected (T i)) (projected (T j))))) ≤ B₀

end AH.Cubic
