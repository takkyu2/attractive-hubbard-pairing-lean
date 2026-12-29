module

public import Pairing.PulseList
public import Pairing.GateService

/-! # Unique elementary gate at any fine time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type}

structure Timed (R : Pins n X) (L : SqR (Grid n X)) : Prop where
  single : singlePulse L Prod.fst
  localTime : ∀ u v, L u v ≠ 0 → u.1 = v.1 ∧ R u.1 = none

end AH.Wick.Clock

namespace AH.Sweep
open Records Wick.Clock

variable {N : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T : Record X N} {u v : Point X I N} {δ : I → X} {t U μ β : ℝ}

theorem entry_exact (h : lines δ t U μ β T u v ≠ 0) :
    ∃ l, service I T u.1 = some l ∧ u.2 = tail δ l ∧ v = (u.1,head δ l) ∧
      lines δ t U μ β T u v = dt N * rate t (μ+U/2) β l := by
  rcases u with ⟨s,x⟩
  cases he : service I T s with
  | none => exact (h (idle_line _ _ _ _ _ _ he _ _)).elim
  | some l =>
    rw [service_line _ _ _ _ _ _ he] at h
    split at h
    · rename_i hx
      have hh : (s,head δ l) = v := of_not_not fun hn => h (by simp [spike,hn])
      exact ⟨l,rfl,hx.symm,hh.symm,by rw [service_line _ _ _ _ _ _ he,hx,← hh]; simp [spike]⟩
    contradiction

theorem timed (δ : I → X) (t U μ β : ℝ) (T : Record X N) :
    Timed (finePins I T) (lines δ t U μ β T) := by
  refine ⟨?_,fun u v h => link_time h⟩
  intro u v p q hu hp he
  obtain ⟨l,hl,h₁,h₂,_⟩ := entry_exact hu
  obtain ⟨m,hm,h₃,h₄,_⟩ := entry_exact hp
  rw [he,hm] at hl
  obtain rfl := Option.some.inj hl
  exact ⟨Prod.ext he (h₁.trans h₃.symm),by rw [h₂,h₄,he]⟩

end AH.Sweep
