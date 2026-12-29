module

public import Pairing.FinePins

/-! # Exact decomposition of the microscopic matrix at every row -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock Records GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {N : ℕ} (δ : I → X) (t U μ β : ℝ) (i : I) (T : Record X N)

abbrev Point (X I : Type) [Fintype X] [Fintype I] (N : ℕ) := Grid (Depth N (width X I)) X

def lines : SqR (Point X I N) := Matrix.of fun p q =>
  match service I T p.1 with
  | none => 0
  | some l => if tail δ l = p.2 then
      (dt N * rate t (μ+U/2) β l)*spike (p.1,head δ l) q else 0

variable {i T}

theorem idle_line (s : Stamp N (width X I)) (h : service I T s = none)
    (x : X) (q : Point X I N) : lines δ t U μ β T (s,x) q = 0 := by simp [lines,h]

theorem service_line (s : Stamp N (width X I)) {l : Index X I} (h : service I T s = some l)
    (x : X) (q : Point X I N) :
    lines δ t U μ β T (s,x) q =
      if tail δ l = x then (dt N * rate t (μ+U/2) β l)*spike (s,head δ l) q else 0 := by
  rw [lines,Matrix.of_apply]
  simp only [h]

omit [AddCommGroup X] in
theorem service_zero (I : Type) [Fintype I] (T : Record X N) : service I T 0 = none := by
  rw [service,dite_eq_right]
  rintro ⟨u,l,_,he⟩
  exact Fin.succ_ne_zero _ he

omit [AddCommGroup X] in
theorem service_tick (I : Type) [Fintype I] (T : Record X N) (u : Fin N) :
    service I T (tick (width X I) u) = none := by
  rw [service,dite_eq_right]
  rintro ⟨i,l,_,he⟩
  exact between i u _ he

variable (i T)

theorem split_spacetime :
    spacetime δ t U μ β i T = backbone (finePins I T) + lines δ t U μ β T := by
  let P := padded 0 (fun j => program δ t U μ β i (dt N) (T j))
  ext ⟨s,x⟩ v
  change sparse P (s,x) v = backbone (finePins I T) (s,x) v + lines δ t U μ β T (s,x) v
  rcases stamp_cases s with rfl|⟨u,k,rfl⟩
  · rw [row_link v P (by simp [P,padded_first,waitAt]) (fine_zero I T),
      idle_line _ _ _ _ _ _ (service_zero I T)]
    simp [P,padded_first,waitAt]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [show clock u (Fin.last (width X I)) = tick (width X I) u from rfl,
      row_link v P (by simp [P,padded_tick,waitAt]) (fine_blank I T u),
      idle_line _ _ _ _ _ _ (service_tick I T u)]
    simp [P,padded_tick,waitAt]
  have hp : P (clock u j.castSucc) = program δ t U μ β i (dt N) (T u) j := padded_row ..
  have hs := serviced_row I T u j
  have hr := fine_row I T u j
  cases he : T u with
  | none =>
    simp [he] at hs hr
    rw [he] at hp
    rw [row_link v P (by simp [hp,program,drive]) hr,service_line _ _ _ _ _ _ hs]
    simp only [hp,program,drive]
  | some p =>
    simp [he] at hs hr
    rw [he] at hp
    rw [idle_line _ _ _ _ _ _ hs,add_zero]
    by_cases hj : j = start X I
    · rw [hj] at hp hr ⊢
      exact row_pin v P p (by simpa [program] using hp) (by simpa using hr)
    rw [row_link (R := finePins I T) v P (by simp [hp,program,hj,waitAt]) (by simpa [hj] using hr)]
    simp [hp,program,hj,waitAt]

end AH.Sweep
