module

public import Pairing.SentryReady
public import Pairing.SlabReady

/-! # Visible slabs with arbitrarily many simultaneous sections -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

variable [Fintype B] {V : Finset (Fin (side n))} {P : Finset (Coord n)}
  {α : B} {v : Fin (side n)}

structure Equipped (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (P : Finset (Coord n)) (V : Finset (Fin (side n)))
    (T : Record X (side n)) (K L h : ℕ) (t U β η : ℝ) : Prop where
  seen : Prepared e δ F c S D T K L h t U β η
  still : ¬motionAt F c S P (projected e S T)
  free : ∀ j ∈ V, T j = none

def central (b : Bin n) (L : ℕ) (v : Fin (side n)) :=
  ∃ j, 2*L ≤ j ∧ j+3*L < b.len ∧ b.stage j = v

omit [Fintype B] in
theorem central.clear (hv : central b L v) :
    Wire.zIndex n v ∈ b.indices ∧ Wire.zIndex n v ∉ b.guards L := by
  obtain ⟨j,hj,hj',rfl⟩ := hv
  rw [Bin.stage,Equiv.apply_symm_apply]
  have he : j < b.len := by omega
  refine ⟨b.slot_mem he,?_⟩
  intro hh
  rcases mem_union.mp hh with hm|hm
  · obtain ⟨k,hk,hk'⟩ := mem_image.mp hm
    rw [mem_range] at hk
    have := b.injective (by omega) he hk'
    omega
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hm
  rw [mem_range] at hk
  have := b.injective (by omega) he hk'
  omega

variable (heq : Equipped e δ F c S D P V T K L h t U β η)
include heq in
theorem Equipped.station (ha : central (D α) L v)
    (hp : (D α).indices ⊆ P) (hs : (D α).indices ⊆ S) (hv : v ∈ V) :
    Station e F c S D T L α v :=
  ⟨ha.clear.1,ha.clear.2,heq.free _ hv,of_not_not fun hn => heq.still ⟨_,hs,hp,hn⟩⟩

include heq in
theorem Equipped.idle (k : ℕ) (hv : faceRows k v ⊆ V) : idleRows k v T :=
  fun j h h' => heq.free j (hv (mem_filter.mpr ⟨mem_univ _,h,h'⟩))

end AH.Census.Group
