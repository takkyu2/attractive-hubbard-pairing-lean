module

public import Pairing.ActiveStages
public import Pairing.SharedGates
import Mathlib.Tactic.Ring

/-! # Exact finite-mesh normalization of the determinant of a moving block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock

variable {X I J : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n : ℕ} {b : Bin n} {l r l' r' : ℕ}
  {e : J ↪ X} {S : Finset (Coord n)} {T : Record X (side n)} {j k : J}
  {δ : I → X} {a : Arc X I}

theorem Window.shared_count (hb : Straight b) (hs : b.indices ⊆ S)
    (hw : Window b (projected e S T) j k l r l' r') (a : Arc X I) :
    let s := fineSpan I (e j) hb hw.a.lt hw.a.bound
    let d := fineSpan I (e k) hb hw.d.lt hw.d.bound
    (shared T s d a).card =
      (Group.active T (stages b (projected e S T) j k (max l l'))).card := by
  intro s d
  let V := Group.active T (stages b (projected e S T) j k (max l l'))
  let f := fun i : Coord n => gateSlot ((Wire.zIndex n).symm i) (Sum.inl a)
  have hf : Function.Injective f :=
    fun _ _ he => (Wire.zIndex n).symm.injective (gate_inj.mp he).1
  have hh : shared T s d a = V.image f := by
    ext u
    rw [shared_iff,mem_image]
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄,hu⟩
      obtain ⟨i,hi,rfl⟩ := (serviced I T).mp hu
      exact ⟨Wire.zIndex n i,(hw.active_iff hb hs i).mpr
        ⟨hi,(inside_stage hb hs hw.a hi _).mp ⟨h₁,h₂⟩,
          (inside_stage hb hs hw.d hi _).mp ⟨h₃,h₄⟩⟩,by simp [f]⟩
    rintro ⟨v,hv,rfl⟩
    obtain ⟨i,rfl⟩ := (Wire.zIndex n).surjective v
    obtain ⟨hi,h₁,h₂⟩ := (hw.active_iff hb hs i).mp hv
    obtain ⟨h₃,h₄⟩ := (inside_stage hb hs hw.a hi (Sum.inl a)).mpr h₁
    obtain ⟨h₅,h₆⟩ := (inside_stage hb hs hw.d hi (Sum.inl a)).mpr h₂
    simp only [f,Equiv.symm_apply_apply]
    exact ⟨h₃,h₄,h₅,h₆,(serviced I T).mpr ⟨i,hi,rfl⟩⟩
  rw [hh,card_image_of_injective V hf]

theorem Window.physical_overlap (hb : Straight b) (hs : b.indices ⊆ S)
    (hw : Window b (projected e S T) j k l r l' r') (hd : Simple δ)
    (hx : e j = src δ a) (hy : e k = dst δ a) (t U μ β : ℝ) :
    let s := fineSpan I (e j) hb hw.a.lt hw.a.bound
    let d := fineSpan I (e k) hb hw.d.lt hw.d.bound
    Wick.Clock.overlap (crossTable t U μ β T s d δ) =
      liveAmplitude T b (projected e S T) j k t β (max l l') := by
  intro s d
  rw [cross_sum _ _ _ _ _ hd (show s.site = src δ a from hx)
    (show d.site = dst δ a from hy),liveAmplitude]
  rw [hw.shared_count hb hs a]

theorem Switch.determinant (hb : Straight b) (hs : b.indices ⊆ S)
    (hj : Switch b (projected e S T) j false l r)
    (hk : Switch b (projected e S T) k true l' r') (h : max l l' < min r r')
    (hd : Simple δ) (hx : e j = src δ a) (hy : e k = dst δ a) (t U μ β : ℝ) :
    let s := fineSpan I (e j) hb hj.ordered hj.right.1
    let d := fineSpan I (e k) hb hk.ordered hk.right.1
    ((backbone (finePins I T)).submatrix (s.paired d) (s.column d) +
      directed (crossTable t U μ β T s d δ)).det =
      liveAmplitude T b (projected e S T) j k t β (max l l') := by
  intro s d
  have hw : Window b (projected e S T) j k l r l' r' := ⟨hj.interval,hk.interval,h⟩
  have h₁ : s.BoundedBy (finePins I T) false true :=
    recorded I hb hs hj.interval hj.left hj.right
  have h₂ : d.BoundedBy (finePins I T) true false :=
    recorded I hb hs hk.interval hk.left hk.right
  have h₃ : s.site ≠ d.site := by
    change e j ≠ e k
    rw [hx,hy]
    exact (Strong.arc_distinct hd _).symm
  rw [Span.block_det h₁ h₂ h₃]
  exact hw.physical_overlap hb hs hd hx hy t U μ β

end AH.Census.Group
