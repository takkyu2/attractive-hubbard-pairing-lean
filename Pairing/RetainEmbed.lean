module

public import Pairing.RetainPrepared
public import Pairing.Parcel

/-! # A common finite index type omitting the sites of the reserved rows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}

variable {a : Arc X I} {u w : Bits J'}
include r

variable {A : Finset (Coord n)}

variable {l₁ l₂ l₃ l₄ : ℕ}

omit r
variable {W W' : Finset X} {M : ℕ} {ι : Fin M ↪ X}
local notation "ψ₁" => (Parcel.home W)
local notation "ψ₂" => (fun _ : ↥W => ())
local notation "ψ₇" => (projected ψ₁ S T)
local notation "ψ₉" => (Fintype.card X)

omit [AddCommGroup X] in
theorem padded_ix (hW : W ⊆ W') (hM : W'.card = M) :
    ∃ ι : Fin M ↪ X, Nonempty (Retain ι ψ₁ (fun j => ι j ∈ W) ψ₂ True ()) ∧
      ∀ j, ι j ∈ W' := by
  let f : ↥W' ≃ Fin M := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hM)
  let g := f.symm.toEmbedding.trans (Parcel.home W')
  let h : ↥W ↪ Fin M := ⟨fun j => f ⟨j.val,hW j.property⟩,fun j k he =>
    Subtype.ext (congrArg (fun i : ↥W' => i.val) (f.injective he))⟩
  have h₀ (j : ↥W) : g (h j) = ψ₁ j := by
    change (f.symm (f ⟨j.val,hW j.property⟩)).val = j.val
    rw [Equiv.symm_apply_apply]
  refine ⟨g,⟨⟨h,h₀,?_,?_⟩⟩,fun j => (f.symm j).property⟩
  · intro j _
    rw [h₀]
    exact eq_true j.property
  intro j hj
  have hh : g j ∈ W := Eq.mpr hj trivial
  exact ⟨⟨_,hh⟩,rfl,g.injective (h₀ ⟨_,hh⟩)⟩

variable [Fintype X]

theorem padded_sites (hM : W.card ≤ M) (hX : M+A.card ≤ ψ₉)
    (he : ∀ i ∈ A, ψ₇ i = none) :
    ∃ ι : Fin M ↪ X, Nonempty (Retain ι ψ₁ (fun j => ι j ∈ W) ψ₂ True ()) ∧
      ∀ i ∈ A, projected ι S T i = none := by
  let f (i : Coord n) := ((tape T i).getD (0,false)).1
  let bad := A.image f \ W
  have hl : W ⊆ univ \ bad := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ x,fun hb => (mem_sdiff.mp hb).2 hx⟩
  have hu : M ≤ (univ \ bad).card := by
    have h₀ : bad.card ≤ A.card := (card_le_card sdiff_subset).trans card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨W',hw,hs,hm⟩ := exists_subsuperset_card_eq hl hM hu
  obtain ⟨ι,⟨r⟩,hh⟩ := padded_ix hw hm
  refine ⟨ι,⟨r⟩,fun i hi => ?_⟩
  cases hv : projected ι S T i with
  | none => rfl
  | some p =>
    obtain ⟨j,v⟩ := p
    exfalso
    have hf : f i = ι j := by
      have ha := hv
      unfold projected readout shown at ha
      split at ha
      · rw [observe_some] at ha
        simp [f,ha,lift]
      contradiction
    have hj : ι j ∈ W := by
      by_contra hn
      exact (mem_sdiff.mp (hs (hh j))).2
        (mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hi,hf⟩,hn⟩)
    obtain ⟨j',_,rfl⟩ := r.up j (eq_true hj)
    have hh' := (r.projected_iff _).mpr hv
    rw [he i hi] at hh'
    contradiction

end Retain
end AH.Census.Group
