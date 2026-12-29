module

public import Pairing.GridSignal

/-! # Cofactor at the identity after an arbitrary stage of the physical sweep -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records Wire

variable {X : Type} [Fintype X] {n m : ℕ}

variable (z x y : X) (R : Fin n → Fin m → Row X) (v : Fin n)

def atTick (x y z : X) (R : Fin n → Fin m → Row X) (v : Fin n) :=
  fun i => if i = tick m v then jump x y else padded z R i

theorem tick_row : sparse (atTick x y z R v) =
    (sparse (padded z R)).updateRow (tick m v,y) (Pi.single (tick m v,x) 1) := by
  ext ⟨i,u⟩ j
  rw [sparse,sparse,Matrix.updateRow_apply,Wick.Clock.row]
  by_cases he : i = tick m v
  · subst i
    by_cases h : u = y
    · subst u
      simp only [Function.comp_apply,atTick,jump,ite_true,zero_mul,one_mul,zero_add,
        Pi.single_apply]
      split_ifs <;> simp_all
    simp [Function.comp_apply,atTick,jump,h,Ne.symm h,Wick.Clock.row,padded_tick,waitAt]
  simp [Function.comp_apply,atTick,he,Wick.Clock.row]

theorem tick_cofactor :
    (sparse (padded z R)).adjugate (tick m v,x) (tick m v,y) =
      (ordered (fun j => run (R j) 0 * if j = v then transfer x y else 1)).trace := by
  rw [adjugate_apply,← tick_row,sparse_value,run,regroup]
  have h₀ : (0 : Fin (n*(m+1)+1)) ≠ tick m v := (Fin.succ_ne_zero _).symm
  simp only [atTick,h₀,ite_false,padded_first,wait_action,one_mul,
    between,padded_row,(tick_strict m).injective.eq_iff,padded_tick,run]
  congr 2
  funext j
  split <;> simp [jump_action,wait_action]

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem staged_signal (T : Record X n) :
    (spacetime δ t U μ β i T).adjugate (tick (width X I) v,x) (tick (width X I) v,y) =
      (ordered (fun j => board δ t U μ β i T j * if j = v then transfer x y else 1)).trace := by
  rw [spacetime,tick_cofactor]
  simp only [run_init]
  rfl

end AH.Sweep
