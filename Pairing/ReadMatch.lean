module

public import Pairing.ReadToken

/-! # A local uniqueness criterion along a single installed trajectory -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

open Heat.Motion Heat.Motion.Passage
variable [Fintype B] {A : B → Bin n} {w w' : Word B I} {z : Slots A w}
    {z' : Slots A w'} {u : Fin (side n)} {a₀ : B}

open Pulse
variable {P' : Block X I n} {G₀ : Finset (Strip X I (side n))}
    {V : Finset (Block X I n)} {t β : ℝ}
local notation "P₀" => (beforeBin A δ x w)
local notation "P₁" => (beforeBin A δ x w')

theorem SignedSteps.matching (hf : SignedSteps A δ T x w z) (hf' : SignedSteps A δ T x w' z')
    (hh : TimedWord A δ T x w z) (hg : TimedWord A δ T x w' z')
    (hs : Simple δ) (hd : ∀ b, w b ≠ none → Identifies δ T (A b) (P₀ b)) :
    w = w' ∧ HEq z z' := by
  have eq (k : ℕ) : ∀ b, (A b).first < k → w b = w' b := by
    induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb
      have hx : P₀ b = P₁ b := by
        refine congrArg (x + ·) (sum_congr rfl fun j _ => ?_)
        by_cases hj : (A j).first < (A b).first
        · rw [ih j (by omega)]
        rw [ite_eq_right hj,ite_eq_right hj]
      by_cases h : w b = none
      · exact h.trans (hh.still hg hx h).symm
      have h' : w' b ≠ none := fun hf => h (hg.still hh hx.symm hf)
      obtain ⟨q,hq,hy,ht,_⟩ := hf b h
      obtain ⟨q',hq',hy',ht',_⟩ := hf' b h'
      have he := hd b h q q' hq hq' hy (hy'.trans hx.symm)
      have hv := ht.symm.trans ((congrArg (fun a : Block X I n => a.upper.site) he).trans ht')
      rw [← hx] at hv
      obtain ⟨d,ha'⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨d',hb'⟩ := Option.ne_none_iff_exists'.mp h'
      rw [ha',hb'] at hv ⊢
      exact congrArg some (hs.unique δ (P₀ b) (a₁ := d) (a₂ := d') hv)
  have he := funext fun b => eq _ b (Nat.lt_succ_self _)
  subst w'
  refine ⟨rfl,heq_of_eq (funext fun l₀ => Fin.ext ?_)⟩
  obtain ⟨q,hq,hy,_,ht⟩ := hf _ l₀.property
  obtain ⟨q',hq',hy',_,ht'⟩ := hf' _ l₀.property
  obtain rfl := hd _ l₀.property q q' hq hq' hy hy'
  have hj := (pins_strict X I).injective (Fin.ext (ht.symm.trans ht'))
  exact (A _).injective (z l₀).isLt (z' l₀).isLt hj

end AH.Census.Group
