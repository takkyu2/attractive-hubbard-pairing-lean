module

public import Pairing.RideSerial
public import Pairing.ClockWatch

/-! # A displayed jump retains its exact slot after restricting the set of rows -/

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
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}

variable {S₁ : Finset (Coord n)} {z : Leap B (↥W)} {u : Fin (D z.bin).len}
    {J J' : Type} {e : J ↪ X} {e' : J' ↪ X}
    {j : J} {j' : J'} {l r : ℕ}

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Switch.migrate (ha : b.indices ⊆ S) (hd : b.indices ⊆ S₁)
    (hx : e j = e' j') (hh : Switch b (projected e S T) j p l r) :
    Switch b (projected e' S₁ T) j' p l r := by
  refine ⟨(projected_mark hd hh.left.1).mpr ?_,(projected_mark hd hh.right.1).mpr ?_,
    hh.ordered,?_⟩
  · rw [← hx]
    exact (projected_mark ha hh.left.1).mp hh.left
  · rw [← hx]
    exact (projected_mark ha hh.right.1).mp hh.right
  intro i q hi
  apply hh.gap i q
  apply (projected_mark ha hi.1).mpr
  rw [hx]
  exact (projected_mark hd hi.1).mp hi

theorem Fired.pulse (g : 𝒢) (hf : Fired e₉ c₉ () S D T z u P)
    (hd : (D z.bin).indices ⊆ S₁) :
    Pulse.Jump e₉ S₁ T (D z.bin) z.arrival z.departure h u.val P := by
  obtain ⟨ha,hk,l,r,l',r',hb,hj',hk',hu,rfl⟩ := hf
  have hs := g.layout.sub z.bin
  have a' := hj'.migrate hs hd (e' := e₉) (j' := z.arrival) rfl
  have d' := hk'.migrate hs hd (e' := e₉) (j' := z.departure) rfl
  rcases g.read.moves z.bin with h₀|⟨i,α,q,q',hw,hp⟩
  · exact (holds h₀ ha ⟨_,_,_,hj'⟩).elim
  obtain ⟨h₁,h₂,_⟩ := hp.describe hw ha hj'
  obtain ⟨h₃,h₄,_⟩ := hp.describe hw hk hk'
  exact ⟨l,r,l',r',hb,⟨a'.interval,d'.interval,by omega⟩,hu.symm,by omega,rfl⟩

end AH.Census.Group
