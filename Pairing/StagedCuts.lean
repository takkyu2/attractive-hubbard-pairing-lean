module

public import Pairing.SingularCuts
public import Pairing.GridMoment

/-! # Simultaneous cuts of the physical determinant at arbitrary ordered ticks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]
  {v w : Fin k → Fin n} {x y : Fin k → X}
  {F : Fin n → Single X}

def ticks (m : ℕ) (v : Fin k → Fin n) := tick m ∘ v

def afters (m : ℕ) (F : Fin n → Single X) :=
  Function.extend (tick (n := n) m) F (fun _ => 1)

theorem afters_apply (m : ℕ) (F : Fin n → Single X) (i : Fin n) :
    afters m F (tick m i) = F i := (tick_strict m).injective.extend_apply ..

theorem afters_field (m : ℕ) (F : Fin n → Single X) (i : Fin n) :
    Wick.field (afters m F) (slots (ticks m v) ∪ slots (ticks m w)) (tick m i) =
      Wick.field F (slots v ∪ slots w) i := by
  simp only [Wick.field,afters_apply,slots,ticks,← image_image,mem_union]
  simp [(tick_strict m).injective.eq_iff]

theorem idle_field (m : ℕ) (F : Fin n → Single X) (i : Fin (n*(m+1)+1))
    (hi : ∀ j, i ≠ tick m j) :
    Wick.field (afters m F) (slots (ticks m v) ∪ slots (ticks m w)) i = 1 := by
  simp [Wick.field,slots,ticks,fun j => (hi j).symm]

theorem regroup_cuts (z : X) (R : Fin n → Fin m → Row X) (F : Fin n → Single X) :
    Wick.amplitude (plain (padded z R)) (afters m F)
      (slots (ticks m v) ∪ slots (ticks m w)) =
      Wick.amplitude (fun i => run (R i) 0) F (slots v ∪ slots w) := by
  have h0 (a : Fin n) : (0 : Fin (n*(m+1)+1)) ≠ tick m a := (Fin.succ_ne_zero _).symm
  rw [Wick.amplitude,Wick.amplitude,regroup]
  simp only [plain_apply,padded_first,padded_row,padded_tick,wait_action,idle_field _ _ _ h0,
    idle_field _ _ _ (fun j => between _ j _),afters_field,one_mul,mul_one,run]

theorem staged_cuts (z : X) (R : Fin n → Fin m → Row X)
    (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ j, F (w j) = f (y j)) :
    (force (sparse (padded z R)) (cutAt (ticks m w) y) (cutAt (ticks m v) x)).det^2 =
      Wick.amplitude (fun i => run (R i) 0) F (slots v ∪ slots w) ^ 2 := by
  rw [← regroup_cuts z R F]
  apply force_fields _ _ _ _ ((tick_strict m).comp hv) ((tick_strict m).comp hw)
    (fun i j => (tick_strict m).injective.ne (hd i j))
  · exact fun i => (afters_apply m F _).trans (hf i)
  · exact fun j => (afters_apply m F _).trans (hg j)
  intro i hi
  rcases mem_union.mp hi with h|h <;> obtain ⟨j,_,rfl⟩ := mem_image.mp h <;>
    simp [padded_tick,waitAt]

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem cut_identity (T : Record X n)
    (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ j, F (w j) = f (y j)) :
    (force (spacetime δ t U μ β i T) (nodes I w y) (nodes I v x)).det^2 =
      Wick.amplitude (board δ t U μ β i T) F (slots v ∪ slots w) ^ 2 := by
  have h := staged_cuts 0 (fun j => program δ t U μ β i (dt n) (T j)) hv hw hd hf hg
  simp only [run_init] at h
  exact h

end AH.Sweep
