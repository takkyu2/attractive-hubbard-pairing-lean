module

public import Pairing.FarRows

/-! # Choosing distinct measured rows by residue class, even for overlapping time intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


theorem shift_mod {N M : ℕ} (x : Fin N) (r : Fin M) (h : x.val + M ≤ N) :
    ∃ y : Fin N, (x ≤ y ∧ y.val ≤ x.val + M) ∧ y.val % M = r.val := by
  have m := r.isLt
  have hx := Nat.mod_lt x.val (show 0 < M by omega)
  have eq := Nat.mod_add_div x.val M
  by_cases hr : x.val % M ≤ r.val
  · refine ⟨⟨r.val + M*(x.val/M),by omega⟩,?_,?_⟩
    · simp only [Fin.le_def]; omega
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt m]
  refine ⟨⟨r.val + M*(x.val/M+1),by rw [Nat.mul_add,Nat.mul_one]; omega⟩,?_,?_⟩
  · simp only [Fin.le_def,Nat.mul_add,Nat.mul_one]; omega
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt m]

theorem arrange {C A : Type} {N : ℕ} (f : C ↪ Fin N)
    (v u : C → A → Fin (side n)) (h : ∀ c j, (v c j).val + 2*N ≤ side n ∧
      (u c j).val + 2*N ≤ side n) :
    ∃ s l, apartRows s l ∧ ∀ c j, slack (v c j) (u c j) N
      (repeatOne (s c j)) (repeatOne (l c j)) := by
  let g (c) : Fin (2*N) := ⟨2*(f c).val,by omega⟩
  let g' (c) : Fin (2*N) := ⟨2*(f c).val+1,by omega⟩
  choose s hs hs' using fun c j => shift_mod (v c j) (g c) (h c j).1
  choose l hl hl' using fun c j => shift_mod (u c j) (g' c) (h c j).2
  refine ⟨s,l,⟨?_,?_,?_⟩,fun c j => ⟨fun _ => hs c j,fun _ => hl c j⟩⟩
  · intro c d j k he
    have eq := hs' c j
    rw [he,hs'] at eq
    dsimp only [g] at eq
    exact f.injective (Fin.ext (by omega))
  · intro c d j k he
    have eq := hl' c j
    rw [he,hl'] at eq
    dsimp only [g'] at eq
    exact f.injective (Fin.ext (by omega))
  intro c d j k he
  have eq := hs' c j
  rw [he,hl'] at eq
  dsimp only [g,g'] at eq
  omega

end AH.Sweep.Panel.Collection
