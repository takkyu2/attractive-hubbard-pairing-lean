module

public import Pairing.CropChain

/-! # An unconstrained exit produces a bounded segment in chronological order -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable [Fintype σ] {S : Finset X}

theorem during.exits (hp : Progress A) (hs : S ⊆ Z)
    (h₁ : ∀ j, (A j).enters.2 ∈ S → (A j).leaves.2 ∈ Z)
    (h₂ : ∀ j, (A j).leaves.2 ∈ S → (A j).enters.2 ∈ Z)
    (hd : during A u w i) (hx : (A i).enters.2 ∈ S) (hy : (A i).leaves.2 ∈ S)
    (ho : ¬enclosed A u w S i) :
    ∃ a b, Ride A a b ∧ relocates A a ∧ relocates A b ∧
      during A u w a ∧ during A u w b ∧ withinSites A Z a b ∧
      ((A a).enters.2 = (A i).enters.2 ∧ (A b).leaves.2 ∉ S ∨
        (A b).leaves.2 = (A i).leaves.2 ∧ (A a).enters.2 ∉ S) := by
  unfold enclosed at ho
  push Not at ho
  obtain ⟨j,hj,hd',he⟩ := ho
  rcases hj with h|h
  · obtain ⟨a,b,ha,hab,hb,hx',hy',hc,hc',hz⟩ := Segment.first_exit
      (x := fun a => (A a).enters.2) (y := fun a => (A a).leaves.2)
      (r := link A) (f := fun a => (A a).enters.1.val) (S := S)
      (link_sites A) (link_time hp) h hx (fun ⟨e,f⟩ => he e f)
    exact ⟨a,b,hab,hc,hc',hd.between hp hd' ha (hab.trans hb),
      hd.between hp hd' (ha.trans hab) hb,
      fun z hu hv => ⟨hs (hz z hu hv),h₁ z (hz z hu hv)⟩,.inl ⟨hx',hy'⟩⟩
  obtain ⟨b,a,hb,hba,ha,hy',hx',hc',hc,hz⟩ := Segment.first_exit
    (x := fun a => (A a).leaves.2) (y := fun a => (A a).enters.2)
    (r := Function.swap (link A)) (f := fun a => n-(A a).enters.1.val) (S := S)
    (fun a b h => (link_sites A b a h).symm) (link_rev hp) (reflTransGen_swap.mpr h)
    hy (fun ⟨e,f⟩ => he f e)
  have hab := reflTransGen_swap.mp hba
  have hₐ := reflTransGen_swap.mp ha
  have hᵦ := reflTransGen_swap.mp hb
  have hz' z (hu : Ride A a z) (hv : Ride A z b) :=
    hz z (reflTransGen_swap.mpr hv) (reflTransGen_swap.mpr hu)
  exact ⟨a,b,hab,hc.symm,hc'.symm,hd'.between hp hd hₐ (hab.trans hᵦ),
    hd'.between hp hd (hₐ.trans hab) hᵦ,
    fun z hu hv => ⟨h₂ z (hz' z hu hv),hs (hz' z hu hv)⟩,.inr ⟨hy',hx'⟩⟩

end AH.Wick.Clock
