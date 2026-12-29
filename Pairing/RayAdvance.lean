module

public import Pairing.RayPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Existence of a supported unit current along an axis-aligned walk -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

open QXY.Dipole
variable {r : ℕ} {x y z : Coord n} {p q : Site n} {A B : Cell n}

def Walk (P : Site n → Prop) (x y : Site n) :=
  ∃ p : Stream n, Detour.sent p x y ∧ ∀ e, p e ≠ 0 → P e.1

variable {P : Site n → Prop} {u : Site n}

theorem rest (P : Site n → Prop) (p : Site n) : Walk P p p :=
  ⟨0,by intro t; simp,by simp⟩

theorem Walk.join (h : Walk P p q) (g : Walk P q u) : Walk P p u := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨b,hb,hq⟩ := g
  refine ⟨a+b,fun t => ?_,?_⟩
  · rw [map_add,ha,hb]; ring
  intro e he
  by_contra hd
  exact he (by rw [Pi.add_apply,not_not.mp (mt (hp e) hd),not_not.mp (mt (hq e) hd),zero_add])

theorem Walk.back (h : Walk P p q) : Walk P q p := by
  obtain ⟨a,ha,hp⟩ := h
  exact ⟨-a,fun t => by rw [map_neg,ha,neg_sub],fun e he => hp e (by simpa using he)⟩

theorem advance (hp : P p) (d : Bool) : Walk P p (p+step d) := by
  refine ⟨fun e => bit (e = (p,d)),?_,?_⟩
  · intro y
    cases d <;> simp [source,unitAt,sub_eq_iff_eq_add,bit] <;> split_ifs <;> norm_num
  intro e he
  have hh : e = (p,d) := by by_contra h; exact he (bit_false h)
  exact hh.symm ▸ hp

theorem rise {i : ℤ} (k : ℕ) (h : ∀ j : ℤ, i ≤ j → j ≤ i+k → P (x,j)) :
    Walk P (x,i) (x,↑(i+k : ℤ)) := by
  induction k with
  | zero => simpa using rest P (x,↑i)
  | succ k ih =>
    refine (ih (fun j hj hj' => h j hj (by omega))).join ?_
    simpa [step,add_assoc] using advance (h (i+k) (by omega) (by omega)) true

theorem climb {i j : ℤ} (h : ∀ k : ℤ, (k-j).natAbs ≤ (i-j).natAbs → P (x,k)) :
    Walk P (x,i) (x,j) := by
  rcases le_total i j with he|he
  · have ha := rise (i := i) (j-i).toNat (fun k h₁ h₂ => h k (by omega))
    rwa [show i+↑(j-i).toNat = j by omega] at ha
  have ha := rise (i := j) (i-j).toNat (fun k h₁ h₂ => h k (by omega))
  rw [show j+↑(i-j).toNat = i by omega] at ha
  exact ha.back

end AH.Cubic.RayPath
