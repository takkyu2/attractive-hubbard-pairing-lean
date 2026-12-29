module

public import Pairing.FieldTimes

/-! # Free placement and independent relabelling of the two lists of fields -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel Wire Filter Topology

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N k m : ℕ} {δ : I → X} {t U μ β : ℝ} {i : I} {F : Fin N → Single X}
  {κ : Type} [Fintype κ] {x y : κ → X} {v w : κ → Fin N}

def posts (I : Type) [Fintype I] (v : κ → Fin N) (x : κ → X) :=
  fun j => (tick (width X I) (v j),x j)

omit [AddCommGroup X] [Fintype κ] in
theorem posts_inj (hv : Function.Injective v) : Function.Injective (posts I v x) :=
  fun _ _ h => hv ((tick_strict _).injective (congrArg Prod.fst h))

def crossings (δ : I → X) (t U μ β : ℝ) (i : I) (v w : κ → Fin N) (x y : κ → X) :=
  ∑ T : Record X N, Panel.forced δ t U μ β i (posts I w y) (posts I v x) T

theorem crossings.rename {τ : Type} [Fintype τ] (hv : Function.Injective w)
    (a b : τ ≃ κ) :
    crossings δ t U μ β i (v ∘ a) (w ∘ b) (x ∘ a) (y ∘ b) =
    crossings δ t U μ β i v w x y := by
  apply sum_congr rfl
  intro T _
  unfold Panel.forced
  apply congrArg (Records.mass U β T * ·)
  have he : Set.range (posts I (w ∘ b) (y ∘ b)) = Set.range (posts I w y) := by
    change Set.range ((posts I w y) ∘ b) = _
    exact b.surjective.range_comp _
  exact force_reorder _ (posts_inj (hv.comp b.injective)) (posts_inj hv) he a (fun _ => rfl)

theorem crossings.packed (hv : Function.Injective w) (a : Fin k ≃ κ) :
    crossings δ t U μ β i v w x y =
    funded δ t U μ β i (v ∘ a) (w ∘ a) (x ∘ a) (y ∘ a) :=
  (crossings.rename hv a a).symm

variable {v' w' : Fin k → Fin N} {x' y' : Fin k → X}

omit [Fintype I] [AddCommGroup X] in
theorem place_fields (hv : StrictMono v') (hw : StrictMono w') (hd : ∀ j l, v' j ≠ w' l)
    (x y : Fin k → X) :
    ∃ F, Fields F v' x w' y := by
  obtain ⟨Q,hu,hl⟩ := generated hv.injective hw.injective hd x y
  refine ⟨Wick.field Q (slots v' ∪ slots w'),hv,hw,hd,?_,?_,?_⟩
  · intro j
    rw [Wick.field,slots,slots,ite_eq_left (mem_union.mpr (.inl (mem_image_of_mem v' (mem_univ j)))),hu]
  · intro j
    rw [Wick.field,slots,slots,ite_eq_left (mem_union.mpr (.inr (mem_image_of_mem w' (mem_univ j)))),hl]
  intro j hj hj'
  rw [Wick.field]
  exact ite_eq_right (by
    intro h
    rcases mem_union.mp h with hh|hh
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hh
      exact hj a rfl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hh
    exact hj' a rfl)

end AH.Sweep
