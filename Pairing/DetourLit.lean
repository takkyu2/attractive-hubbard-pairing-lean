module

public import Pairing.ScanPath
public import Pairing.PathLocal

/-! # The part of the dual obstruction touching the reference route -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Detour
open QXY QXY.Ray QXY.Dipole Park

variable {n : ℕ} {a b x y z : Site n} {e : Bond n} {p : Stream n}
  {A B U V P Q : Finset (Site n)} {R S T W : Finset (Bond n)}

def lit (U B : Finset (Site n)) :=
  U.filter fun x => ∃ P, linked P ∧ P ⊆ U ∧ x ∈ P ∧ ∃ y ∈ P, y ∈ B

theorem belongs : x ∈ lit U B ↔ ∃ P, linked P ∧ P ⊆ U ∧ x ∈ P ∧ ∃ y ∈ P, y ∈ B := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨P,_,hp,hx,_⟩ := h
  exact hp hx

theorem lit_in (U B : Finset (Site n)) : lit U B ⊆ U := filter_subset ..

theorem lit_mono (B : Finset (Site n)) (h : U ⊆ V) : lit U B ⊆ lit V B := by
  intro x hx
  obtain ⟨P,hp,hs,he,hy⟩ := belongs.mp hx
  exact belongs.mpr ⟨P,hp,hs.trans h,he,hy⟩

theorem lit_fixed (h : lit U B ⊆ V) : lit U B ⊆ lit V B := by
  intro x hx
  obtain ⟨P,hp,hs,he,hy⟩ := belongs.mp hx
  exact belongs.mpr ⟨P,hp,fun _ hz => h (belongs.mpr ⟨P,hp,hs,hz,hy⟩),he,hy⟩

theorem lit_stable (U B : Finset (Site n)) : stable U (lit U B) := by
  intro x hx y hy he
  have h (x y : Site n) (hy : y ∈ U) (he : dist x y ≤ 1) (hx : x ∈ lit U B) :
      y ∈ lit U B := by
    obtain ⟨P,hp,hs,he',z,hz,hb⟩ := belongs.mp hx
    exact belongs.mpr ⟨_,hp.add_point he' he,insert_subset_iff.mpr ⟨hy,hs⟩,mem_insert_self ..,
      z,mem_insert_of_mem hz,hb⟩
  exact ⟨h x y hy he,h y x hx (by rw [dist_symm]; exact he)⟩

def track (p : Stream n) := univ.filter fun e => p e ≠ 0

@[simp] theorem on_track : e ∈ track p ↔ p e ≠ 0 := by simp [track]

def zone (p : Stream n) (S : Finset (Bond n)) := lit (Park.ends S) (Park.ends (track p))

def watch (p : Stream n) (S : Finset (Bond n)) := track p ∪ incident (zone p S)

def usable (p : Stream n) (S : Finset (Bond n)) := watch p S \ S

theorem zone_mono (p : Stream n) (h : S ⊆ W) : zone p S ⊆ zone p W :=
  lit_mono _ (ends_mono h)

theorem watch_mono (p : Stream n) (h : S ⊆ W) : watch p S ⊆ watch p W :=
  union_subset_union_right (incident_mono (zone_mono p h))

theorem zone_in (hs : S ⊆ W) (he : ∀ e ∈ watch p W, e ∈ S → e ∈ T) :
    zone p S ⊆ zone p T := by
  apply lit_fixed
  intro x hx
  have ha := zone_mono p hs hx
  obtain ⟨e,h',rfl|rfl⟩ := ends_mem.mp (lit_in _ _ hx)
  · exact ends_tail (he e (mem_union_right _ (incident_iff.mpr (.inl ha))) h')
  exact ends_head (he e (mem_union_right _ (incident_iff.mpr (.inr ha))) h')

theorem usable_eq (hs : S ⊆ W) (ht : T ⊆ W)
    (he : ∀ e ∈ watch p W, e ∈ S ↔ e ∈ T) : usable p S = usable p T := by
  have hz := Subset.antisymm (zone_in hs (T := T) fun e ha => (he e ha).mp)
    (zone_in ht fun e ha => (he e ha).mpr)
  have hw : watch p S = watch p T := by rw [watch,watch,hz]
  ext e
  rw [usable,usable,hw,mem_sdiff,mem_sdiff]
  exact and_congr_right fun ha => not_congr (he e (watch_mono p ht ha))

end AH.Detour
