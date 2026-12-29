module

public import Pairing.DyadClock
public import Pairing.HeatMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # From lifted displacement to the width seen by a test bridge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x : X}

omit [Fintype I] [Fintype B] in
theorem diff_walk (h : S ⊆ T) (δ : I → X) (w : Word B I) :
    walked δ T w - walked δ S w = walked δ (T \ S) w :=
  sub_eq_iff_eq_add.mpr (sum_sdiff h).symm

omit [Fintype I] [Fintype B] in
theorem lifted_site (S : Finset B) (w : Word B I) (i : I) :
    (Spectral.dist (g.lay.symm (walked δ S w) i):ℝ) ≤ |(lifted S w i:ℝ)| := by
  rw [walked_project,← Int.cast_abs]
  have h := int_dist (L := L) (lifted S w i)
  exact_mod_cast (show (Spectral.dist ((lifted S w i:ℤ) : ZMod L) : ℤ) ≤ |lifted S w i| by
    rcases le_total 0 (lifted S w i) with hp|hp
    · rw [abs_of_nonneg hp]; omega
    rw [abs_of_nonpos hp]; omega)

omit [Fintype B] in
theorem width_later [Nonempty I] (h : S ⊆ T) (hs : 1 ≤ σ)
    (hx : mileage g (z + walked δ S w - x) ≤ 1)
    (ht : ∀ i, |(lifted (T \ S) w i:ℝ)| ≤ K*σ) :
    (Spectral.width (g.lay.symm (z + walked δ T w - x)):ℝ) ≤ (K+1)*σ := by
  let r := z + walked δ S w - x
  have e : z + walked δ T w - x = r + walked δ (T \ S) w := by
    rw [← diff_walk h]
    dsimp [r]; abel
  rw [e,Spectral.width]
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun i => Spectral.dist (g.lay.symm (r + walked δ (T \ S) w) i))
  rw [hi,map_add,Pi.add_apply]
  have hh : Spectral.dist (g.lay.symm r i) ≤ 1 :=
    (single_le_sum (f := fun j => Spectral.dist (g.lay.symm r j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx
  apply (Nat.cast_le.mpr (dist_plus _ _)).trans
  rw [Nat.cast_add]
  have ha : (Spectral.dist (g.lay.symm r i):ℝ) ≤ 1 := by exact_mod_cast hh
  linarith only [ha,hs,(lifted_site g (T \ S) w i).trans (ht i)]

end AH.Census.Group.Heat.Motion
