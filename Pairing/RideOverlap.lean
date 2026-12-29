module

public import Pairing.RideWord
public import Pairing.Parcel
public import Pairing.Contact

/-! # A switch in a common bin is visible to either spatial observer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "e₈" => (Parcel.home W')
local notation "c₈" => (fun _ : ↥W' => ())
local notation "𝒯" => Tagged e₉ c₉ () S T

theorem Tagged.restrict_home (hs : b.indices ⊆ S) (ha : 𝒯 b p s)
    (he : s.site ∈ W') : Tagged e₈ c₈ () S T b p s := by
  obtain ⟨z,l,r,hb,hh,_,rfl⟩ := ha
  let y : ↥W' := ⟨e₉ z,he⟩
  have ht : Switch b (projected e₈ S T) y p l r := by
    refine ⟨(projected_mark hs hh.left.1).mpr ((projected_mark (e := e₉) (j := z) hs hh.left.1).mp hh.left),
      (projected_mark hs hh.right.1).mpr ((projected_mark (e := e₉) (j := z) hs hh.right.1).mp hh.right),
      hh.ordered,?_⟩
    intro u q hu
    exact hh.gap u q ((projected_mark (e := e₉) (j := z) hs hu.1).mpr ((projected_mark (e := e₈) (j := y) hs hu.1).mp hu))
  exact ⟨y,l,r,hb,ht,rfl,rfl⟩

theorem Tagged.near_home (ha : 𝒯 b false s) (hd : 𝒯 b true d)
    (hr : regularBin e₉ δ c₉ () b (projected e₉ S T) h) :
    nextTo δ s.site d.site ∧ nextTo δ d.site s.site := by
  obtain ⟨j,l,r,_,hj,_,rfl⟩ := ha
  obtain ⟨k,l',r',_,hk,_,rfl⟩ := hd
  obtain ⟨_,_,a,h₁,h₂⟩ := hr.coupled (c := ()) (j := j) (k := k) rfl rfl hj hk
  exact ⟨⟨a,h₁,h₂⟩,rev a,by simpa [fineSpan] using h₂,by simpa [fineSpan] using h₁⟩

end AH.Census.Group
