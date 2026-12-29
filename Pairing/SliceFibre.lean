module

public import Pairing.SliceMeasure
public import Pairing.FibreAxis

/-! # Sharing the table forces actual trajectories to agree off the selected plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray


def unchanged {K C I Y X : Type} (d : Y → K × C) (k : K)
    (r r' : I ≃ Y) (f f' : I → X) :=
  ∀ i, (d (r i)).1 ≠ k → r i = r' i ∧ f i = f' i

namespace Mix.Axis

variable {J K C E : Type} [Fintype C] [Fintype E] [Fintype K] {η : ℝ}
  {u v : E → C} {p : Bool → K × C}
  {M : Mix (Stack.lift K u) (Stack.lift K v) p η J}
  {N : ℕ} {s : K × E → ℤ} (A : M.Axis N s)

def localError (W : M.Field) (B : ℝ) :=
  ∀ k j r f r' f', M.live j r f → M.live j r' f' →
    unchanged (M.part j).d k r r' f f' →
    |W j r f - W j r' f' - (A.displacement j r f - A.displacement j r' f')| ≤ B

theorem local_diff {W : M.Field} {B : ℝ} (he : A.localError W B) {o w : M.plan.Out}
    {k : K} (ho : M.supported o) (hw : M.supported w)
    (hk : M.plan.outside k o = M.plan.outside k w) :
    |M.read W o - M.read W w -
      (((∑ i, A.step o i : ℤ):ℝ)/N - ((∑ i, A.step w i : ℤ):ℝ)/N)| ≤ B := by
  rcases o with ⟨j,r,a,b⟩
  rcases w with ⟨j',r',a',b'⟩
  have h : M.plan.index ⟨j,r,a,b⟩ = M.plan.index ⟨j',r',a',b'⟩ := congrArg Sigma.fst hk
  change (⟨j,a⟩ : M.plan.Key) = ⟨j',a'⟩ at h
  cases h
  have ht : hidePlane k (M.plan.d j) r = hidePlane k (M.plan.d j) r' :=
    eq_of_heq (Sigma.mk.inj hk).2
  refine he k _ _ _ _ _ ho hw ?_
  intro i hi
  have hd := congrFun ht i
  have hn : (M.plan.d j (r i)).1 ≠ k := hi
  change (if (M.plan.d j (r i)).1 = k then none else some (r i)) =
    (if (M.plan.d j (r' i)).1 = k then none else some (r' i)) at hd
  rw [ite_eq_right hn] at hd
  split at hd
  · contradiction
  have hr := Option.some.inj hd
  refine ⟨hr,?_⟩
  change j.2.1 i ⟨r i,none⟩ = j.2.1 i ⟨r' i,none⟩
  rw [hr]

end Mix.Axis
end AH.Fibre
