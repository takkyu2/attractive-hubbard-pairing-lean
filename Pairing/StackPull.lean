module

public import Pairing.StackWind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Project simultaneous label failures onto a specified plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Stack Plate Risk QXY QXY.Dipole
variable {n : ℕ} {K : Type} [Fintype K] {k : K} {D : ℝ} {T : Rates η D}
  {p' : Bool → K × Site n}
  {L : Plan (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p' η J}
  {x : Ω → L.Out}

attribute [local instance] keys

def sliceAt {Y : Type} [Fintype Y] (k : K) (U : Finset (K × Y)) :=
  univ.filter fun y => (k,y) ∈ U

omit [Fintype K] in
theorem slice_iff {Y : Type} [Fintype Y] {U : Finset (K × Y)} {y : Y} :
    y ∈ sliceAt k U ↔ (k,y) ∈ U := by simp [sliceAt]

omit [Fintype K] in
theorem slice_tail {Y : Type} [Fintype Y] {X : Ω → Finset (K × Y)} {q : ℝ}
    (h : ∀ F, μ (fun o => bit (F ⊆ X o)) ≤ q^F.card) (k : K) (S : Finset Y) :
    μ (fun o => bit (S ⊆ sliceAt k (X o))) ≤ q^S.card := by
  let f : Y ↪ K × Y := ⟨fun y => (k,y),fun _ _ he => congrArg Prod.snd he⟩
  have hh := h (S.map f)
  rw [card_map] at hh
  refine le_trans (μ.mono fun o => bit_mono fun he => ?_) hh
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
  exact slice_iff.mp (he hy)

namespace Plan
def scarce (L : Plan (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p' η J)
    (T : Rates η D) (k : K) (o : L.Out) :=
  sliceAt k (starved (Stack.lift K Prod.fst) (Stack.lift K tip)
    (L.index o).2 T.B (1000000*T.h+T.h) T.R (L.current o))

theorem Samples.slice_extra (h : L.Samples μ x Z) (hz : 0 < Z) (T : Rates η D) (k : K) :
    Thin μ starting (fun o => sliceAt k (L.extra T.H T.B (x o))) :=
  thin_of_subsets (Real.exp_pos _).le T.surplus (slice_tail (h.extra hz T.H T.B) k)

theorem Samples.slice_tail (h : L.Samples μ x Z) (hz : 0 < Z) (T : Rates η D) (k : K) :
    Thin μ star (fun o => Park.ends (L.scarce T k (x o))) := by
  have hh : Sparse μ (2*Low.price η T.B ((T.R:ℝ)+((1000000*T.h+T.h:ℕ):ℝ)))
      (fun o => L.scarce T k (x o)) :=
    Label.slice_tail (h.tail hz T.B (1000000*T.h+T.h) T.R) k
  exact hh.thin (mul_nonneg (by norm_num) (Real.exp_pos _).le) T.eligible

end Plan
end AH.Label
