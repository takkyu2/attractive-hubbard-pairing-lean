module

public import Pairing.ReverseCut

/-! # Measurements on two consecutive strings of idle rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel Spectral Filter Topology

variable {n k m a b r : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {x y : Fin k → X} {θ : ℝ} {z₁ z₂ : Fin k → Fin n}

def faceSlots (a b : ℕ) (z₁ z₂ : Fin k → Fin n) :=
  (∀ j, (z₁ j).val = a+j.val) ∧ (∀ j, (z₂ j).val = a+k+2*b+j.rev.val)

def funded (δ : I → X) (t U μ β : ℝ) (i : I) (z₁ z₂ : Fin k → Fin n) (x y : Fin k → X) :=
  ∑ T : Record X n, Panel.forced δ t U μ β i (nodes I z₂ y) (nodes I z₁ x) T

omit [Fintype X] [AddCommGroup X] in
theorem actual_slots (x y : Fin k → X) (a b r : ℕ) :
    let d := (splice a b x (zeroCuts X) y).suffix r
    faceSlots a b d.v (d.w ∘ Fin.rev) := by
  intro d
  constructor
  · intro j
    change (stack (Fin.natAdd a ∘ (id : Fin k → Fin k))
      (stack (Fin.natAdd b ∘ (zeroCuts X).v) (Fin.natAdd b ∘ noneAt (Fin k)))
        (Fin.castAdd 0 j)).val = a + j.val
    rw [stack_left]
    rfl
  intro j
  simp only [d,Cuts.suffix,splice,spanCount,Function.comp_apply,Fin.val_castAdd]
  rw [show Fin.cast (by omega : k+0 = 0+(0+k)) (Fin.rev j) =
    Fin.natAdd 0 (Fin.natAdd 0 (Fin.rev j)) from Fin.ext (by simp),
    stack_right,stack_right]
  simp only [Fin.val_natAdd,Function.comp_apply,id_eq]
  omega

theorem data_slot {N : ℕ} (h : N = spanCount k 0 a b + r)
    {z₁ z₂ : Fin k → Fin N} (hz : faceSlots a b z₁ z₂) :
    funded δ t U μ β i z₁ z₂ x y =
      cutMass δ t U μ β i ((splice a b x (zeroCuts X) y).suffix r) := by
  subst N
  let c := (splice a b x (zeroCuts X) y).suffix r
  have hu := actual_slots x y a b r
  have h₁ : z₁ = c.v := funext fun j => Fin.ext ((hz.1 j).trans (hu.1 j).symm)
  have h₂ : z₂ = c.w ∘ Fin.rev := funext fun j => Fin.ext ((hz.2 j).trans (hu.2 j).symm)
  rw [h₁,h₂]
  exact reverse_total ((splice_ok a b x (zero_holds X) y).suffix r)
    (splice_starts a b x y) (splice_ends a b x y)

theorem actual_price (h : θ ∈ Set.Icc (0:ℝ) (1/4)) (hn : 4*k+2*0 ≤ n)
    (ha : a ≤ long k 0 θ n) (hz : faceSlots a (short θ n) z₁ z₂) :
    funded δ t U μ β i z₁ z₂ x y =
      cutMass δ t U μ β i (aligned θ n x (zeroCuts X) y) := by
  let r := long k 0 θ n - a
  have hr : r ≤ long k 0 θ n := Nat.sub_le ..
  have he : long k 0 θ n - r = a := by unfold r; omega
  have hh := inset_time h hn hr
  rw [he] at hh
  rw [data_slot hh.symm hz,← inset_price δ t U μ β i x y (zero_holds X) hr,inset,he]

end AH.Sweep
