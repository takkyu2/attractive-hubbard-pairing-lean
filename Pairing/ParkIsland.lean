module

public import Pairing.ParkCut

/-! # Maximal unit-connected sets are determined by all separating cuts -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

def linked (P : Finset (Site n)) :=
  P.Nonempty ∧ ∀ V, stable P V → ∀ x ∈ P, ∀ y ∈ P, x ∈ V ↔ y ∈ V

structure Island (U P : Finset (Site n)) : Prop where
  chain : linked P
  inside : P ⊆ U
  closed : stable U P

def component (U : Finset (Site n)) (x : Site n) :=
  U.filter fun y => ∀ V, stable U V → (x ∈ V ↔ y ∈ V)

theorem stable.inter (h : stable U P) (hs : stable P V) : stable U (P ∩ V) := by
  intro x hx y hy he
  have ha := h x hx y hy he
  rw [mem_inter,mem_inter]
  exact ⟨fun hh => ⟨ha.mp hh.1,(hs x hh.1 y (ha.mp hh.1) he).mp hh.2⟩,
    fun hh => ⟨ha.mpr hh.1,(hs x (ha.mpr hh.1) y hh.1 he).mpr hh.2⟩⟩

theorem self_mem (hx : x ∈ U) : x ∈ component U x :=
  mem_filter.mpr ⟨hx,fun _ _ => Iff.rfl⟩

theorem component_stable (U : Finset (Site n)) (x : Site n) :
    stable U (component U x) := by
  intro y hy z hz h
  rw [component,mem_filter,mem_filter]
  exact ⟨fun k => ⟨hz,fun V hv => (k.2 V hv).trans (hv y hy z hz h)⟩,
    fun k => ⟨hy,fun V hv => (k.2 V hv).trans (hv y hy z hz h).symm⟩⟩

theorem island (hx : x ∈ U) : Island U (component U x) := by
  refine ⟨⟨⟨x,self_mem hx⟩,?_⟩,filter_subset ..,component_stable U x⟩
  intro V hv y hy z hz
  have h := (component_stable U x).inter hv
  have hh := ((mem_filter.mp hy).2 _ h).symm.trans ((mem_filter.mp hz).2 _ h)
  simpa only [mem_inter,hy,hz,true_and] using hh

theorem linked.into (h : linked P) (hs : P ⊆ U) (hq : stable U Q)
    (hx : x ∈ P) (hx' : x ∈ Q) : P ⊆ Q :=
  fun y hy => (h.2 Q (hq.down hs) x hx y hy).mp hx'

theorem Island.eq (h : Island U P) (h' : Island U Q) (hx : x ∈ P) (hx' : x ∈ Q) :
    P = Q :=
  Subset.antisymm (h.chain.into h.inside h'.closed hx hx')
    (h'.chain.into h'.inside h.closed hx' hx)

theorem Island.identify (h : Island U P) (hx : x ∈ P) : component U x = P :=
  (island (h.inside hx)).eq h (self_mem (h.inside hx)) hx

end AH.Park
