module

public import Pairing.TrioQuiet

/-! # Quiet margins at the two outer cuts of a scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

variable {K k h r : ℕ} {V V' : Finset (Fin (side n))} {P' : Finset (Coord n)}
    {X I : Type} [AddCommGroup X] {δ : I → X} {W : Finset X}
    {T : Record X (side n)} {t' U μ β η : ℝ} {x' : X}
local notation "𝚨" => Parcel.home W
local notation "𝚩" => (fun _ : ↥W => ())
local notation "𝚪" => (Equipped 𝚨 δ 𝚩 () 𝓢₇ 𝓓₇ F.reserved V T K L h t' U β η)
local notation "𝚫" => (slideTime 𝓢₇ (2*L))
local notation "𝚬" => (fun y => Bin.later (F.bins y) (2*L))
local notation "𝚭" => (Equipped 𝚨 δ 𝚩 () 𝚫 𝚬 P' V' T K L h t' U β η)
local notation "𝚮" => (Cleared δ 𝓢₇ 𝓓₇ T L)

variable {F}

theorem cut_cleared (h₀ : 𝚪) (h₁ : 𝚭) (hp : 0 < L) (he : 2*L ≤ F.edge)
    (hx : innerSite δ W x') (i : Fin p) (t : Bool) : 𝚮 (F.cut i t) x' := by
  refine ⟨F.slot_in (i,some t) ?_,twin_marks h₀ h₁ hp he hx.1,W,hx,?_⟩
  · rw [F.mem,F.moment]
    simp only [extent]
    omega
  intro b u hu ha hb
  have hb' : b = (i,some t) := F.unique hu ((F.mem _ _).mpr (by
    rw [F.moment] at ha hb
    simp only [extent]
    omega))
  subst b
  exact of_not_not fun hn => h₀.still ⟨_,F.slot_in _,F.reserved_in i t,hn⟩

end AH.Census.Group.Trio
