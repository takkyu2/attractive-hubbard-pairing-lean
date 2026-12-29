module

public import Pairing.ScreenTension

/-! # Number the unchanged complement once for both interiors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ : Type}

theorem complete [Fintype ι] [Fintype σ] {f : ι → σ} (hi : Function.Injective f) :
    ∃ e : (ι ⊕ Fin (Fintype.card σ - Fintype.card ι)) ≃ σ,
      ∀ i, e (.inl i) = f i := by
  let P := fun x => x ∈ Set.range f
  let g := Equiv.ofInjective f hi
  let h := Equiv.sumCompl P
  have hg : Fintype.card ι = Fintype.card {x // P x} := Fintype.card_congr g
  have hh := Fintype.card_congr h
  rw [Fintype.card_sum] at hh
  let u : Fin (Fintype.card σ - Fintype.card ι) ≃ {x // ¬P x} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  exact ⟨(g.sumCongr u).trans h,fun _ => rfl⟩

theorem same_chart {e : (ι ⊕ κ) ≃ σ} {f : ι → σ} {f' : τ → σ}
    (he : ∀ i, e (.inl i) = f i) (hi : Function.Injective f')
    (hh : Set.range f = Set.range f') :
    ∃ e' : (τ ⊕ κ) ≃ σ, (∀ i, e' (.inl i) = f' i) ∧ ∀ k, e' (.inr k) = e (.inr k) := by
  let p : τ ⊕ κ → σ := Sum.elim f' (fun k => e (.inr k))
  have hn (i : τ) (k : κ) : f' i ≠ e (.inr k) := by
    obtain ⟨j,hj⟩ := show f' i ∈ Set.range f by rw [hh]; exact ⟨_,rfl⟩
    rw [← hj,← he]
    exact fun h => Sum.inl_ne_inr (e.injective h)
  have hp : Function.Bijective p := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg _ (hi h)
      · exact (hn i j h).elim
      · exact (hn j i h.symm).elim
      exact congrArg _ (Sum.inr.inj (e.injective h))
    intro u
    obtain ⟨i|k,rfl⟩ := e.surjective u
    · obtain ⟨j,hj⟩ := show f i ∈ Set.range f' by rw [← hh]; exact ⟨_,rfl⟩
      exact ⟨.inl j,hj.trans (he i).symm⟩
    exact ⟨.inr k,rfl⟩
  exact ⟨Equiv.ofBijective p hp,fun _ => rfl,fun _ => rfl⟩

structure Chart (f : ι → σ) (v : κ → σ) where
  equiv : (ι ⊕ κ) ≃ σ
  inside : ∀ i, equiv (.inl i) = f i
  outer : ∀ i, equiv (.inr i) = v i

namespace Chart

variable {f g : ι → σ} {v w : κ → σ} (e : Chart f v)
include e

theorem away (k : κ) : v k ∉ Set.range f := by
  rintro ⟨i,h⟩
  rw [← e.inside,← e.outer] at h
  exact Sum.inl_ne_inr (e.equiv.injective h)

theorem into {z : σ} (hz : z ∉ Set.range f) : ∃ i, v i = z := by
  obtain ⟨i|k,rfl⟩ := e.equiv.surjective z
  · exact (hz ⟨i,(e.inside _).symm⟩).elim
  exact ⟨k,(e.outer k).symm⟩

theorem inj : Function.Injective v := fun i j h => Sum.inr.inj (e.equiv.injective
  ((e.outer i).trans (h.trans (e.outer j).symm)))

theorem split (d : Chart g w) (M : SqR σ) :
    M.submatrix e.equiv d.equiv =
      fromBlocks (M.submatrix f g) (M.submatrix f w) (M.submatrix v g) (M.submatrix v w) := by
  ext (i|i) (j|j) <;> simp [e.inside,e.outer,d.inside,d.outer]

theorem outer_eq : e.equiv ∘ Sum.inr = v := funext e.outer

end Chart
end AH.Wick.Patch
