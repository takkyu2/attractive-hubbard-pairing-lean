module

public import Pairing.PinCheck
public import Pairing.SoloExtent

/-! # Joint admissibility follows from protected transitions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B C : Type} [AddCommGroup X] [Fintype B] [Fintype C]
    {δ : I → X} {x y x' y' : X} {p : Bool → X} {s s' : Option Bool}
    {F : B → X → Bool → Prop} {F' : C → X → Bool → Prop}
    {d : B → ℕ} {d' : C → ℕ} {v v' : Trip X B C I}
    {b : B} {k l : ℕ} {w w' : Word B I}
local notation "𝐗" => (site δ d x w)
local notation "𝓡" => BinTrip δ d d' F F' p

theorem site_changes (hs : Simple δ) (hd : Injective d) (hw : w b ≠ none) :
    𝐗 (d b) ≠ 𝐗 (d b+1) := by
  rw [site_step hd]
  cases he : w b with
  | none => exact (hw he).elim
  | some j => exact (hs.distinct _ _ j).symm

theorem BinPath.clear_of_ne (h : BinPath δ d F x w) (g : BinPath δ d F y w')
    (hs : Simple δ) (hd : Injective d) (hne : x ≠ y) : clear δ d x y w w' := by
  refine ⟨h.apart_at g hne,fun b hb hb' k hk l hl => ⟨h.separated g hne hk hl,?_⟩⟩
  intro he
  have hm := (g b).change (site_changes hs hd hb') (site_pair hl)
  have hv := (h b).guard (site_changes hs hd hb) _ (site_pair hk) _ (.inr he) hm
  exact disjoint_left.mp ((h b).separate (g b) (h.apart_at g hne _)) hv (site_pair hl)

theorem BinTrip.joint_of_ne (h : 𝓡 x y s v) (g : 𝓡 x' y' s' v')
    (hs : Simple δ) (hd : Injective d) (hd' : Injective d') (hne : x ≠ x') :
    joint δ d d' x x' v v' :=
  ⟨h.early.clear_of_ne g.early hs hd hne,
    h.late.clear_of_ne g.late hs hd' (h.distinct g hne).2.1⟩

end AH.Census.Group.Heat.Motion.Passage
