module

public import Pairing.TrioSplit
public import Pairing.TrioCuts
public import Pairing.RideSignals

/-! # Both extremal times of every subband are protected against physical jumps -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Heat.Motion Trio

variable {n p r s : ℕ} {F : Trio n p} {f : Slot r → Slot p} {b : Slot r}
local notation "τ" => (fun j => Bin.first (F.bins (f j)))

theorem Trio.RangeAt.guarded (hf : RangeAt f s) (hb : (f b).2 = none) :
    b ∉ edgeTimes τ := by
  have ha : b.2 = none := (hf b).2.symm.trans hb
  have hp := F.pos
  have hs := F.size
  intro he
  rcases edge_iff.mp he with he|he
  · have h := he (b.1,some false)
    simp only [F.first,base,beginAt,(hf _).1,(hf _).2,ha,Trio.shift] at h
    omega
  have h := he (b.1,some true)
  simp only [F.first,base,beginAt,(hf _).1,(hf _).2,ha,Trio.shift] at h
  omega

variable {X I ι : Type} [Fintype X] [Fintype I] [Fintype ι] [AddCommGroup X]
  {δ : I → X} {W Y₁ Y : Finset X} [Nonempty ↥W] {T : Record X (side n)}
  {K L h : ℕ} {a₁ a₂ v : Fin (side n)} {q₀ : ι → X} {j₀ : ι}
  (F₇ : Fleet δ W F.full.indices F.bins T K L h a₁ v a₂ Y₁ Y q₀)
local notation "ψ" => (projected (Parcel.home W) F.full.indices T)
local notation "ϕ" => (fun _ : ↥W => ())

theorem Fleet.guarded (hf : RangeAt f s) (hs : ¬motionAt ϕ () F.full.indices F.reserved ψ)
    (hb : (F₇.words j₀ ∘ f) b ≠ none) : b ∉ edgeTimes τ := by
  apply hf.guarded
  apply F.move hs
  obtain ⟨_,_,_,ha,_⟩ := (F₇.roster.fires ⟨(j₀,f b),hb⟩).tags
  exact mem_filter.mpr ⟨mem_univ _,ha.changes⟩

end AH.Census.Group
