module

public import Pairing.BinLine
public import Pairing.ReadTrace

/-! # Protected trajectories through a pair of bands, with a possible central jump -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B C ι : Type} [AddCommGroup X] [Fintype B] [Fintype C]
  {δ : I → X} {x y x' y' : X} {p : Bool → X} {s s' : Option Bool}
  {F G H : B → X → Bool → Prop} {F' G' H' : C → X → Bool → Prop}
  {d : B → ℕ} {d' : C → ℕ} {v v' : Trip X B C I}
  {α γ : ι → X} {q : ι → Option Bool} {tr : ι → Trip X B C I} {Z : Finset ι}

structure BinTrip (δ : I → X) (d : B → ℕ) (d' : C → ℕ)
    (F : B → X → Bool → Prop) (F' : C → X → Bool → Prop) (p : Bool → X)
    (x y : X) (s : Option Bool) (v : Trip X B C I) : Prop where
  early : BinPath δ d F x v.2.2.1
  late : BinPath δ d' F' v.2.1 v.2.2.2
  left : dest δ v.2.2.1 = v.1 - x
  right : dest δ v.2.2.2 = y - v.2.1
  mid : middle p v.1 v.2.1 s
  clear : s = none → ∀ z, v.1 ≠ p z

namespace BinTrip
variable (h : BinTrip δ d d' F F' p x y s v) (g : BinTrip δ d d' F F' p x' y' s' v')
include h g

theorem distinct (hx : x ≠ x') : v.1 ≠ v'.1 ∧ v.2.1 ≠ v'.2.1 ∧ y ≠ y' := by
  have hl := h.early.arrive g.early hx h.left g.left
  have hr : v.2.1 ≠ v'.2.1 := by
    have hh := h.mid
    have hg := g.mid
    cases s <;> cases s' <;> simp only [middle] at hh hg
    · rwa [← hh,← hg]
    · exact fun he => h.clear rfl _ (hh.trans (he.trans hg.2))
    · exact fun he => g.clear rfl _ (hg.trans (he.symm.trans hh.2))
    next z z' =>
      intro he
      have hz : p (!z) = p (!z') := hh.2.symm.trans (he.trans hg.2)
      cases z <;> cases z' <;> exact hl (hh.1.trans (by first | exact hg.1.symm | exact hz.symm.trans hg.1.symm))
  exact ⟨hl,hr,h.late.arrive g.late hr h.right g.right⟩

theorem same (hp : Injective p) (hx : x = x') : s = s' ∧ y = y' ∧ v.1 = v'.1 ∧ v.2.1 = v'.2.1 := by
  have hl : v.1 = v'.1 := by
    rw [← final_position d h.left,← final_position d g.left]
    exact h.early.same_at g.early hx _
  have hh := h.mid
  have hc := h.clear
  rw [hl] at hh hc
  obtain ⟨hs,hr⟩ := split_port hp hh g.mid hc g.clear
  refine ⟨hs,?_,hl,hr⟩
  rw [← final_position d' h.right,← final_position d' g.right]
  exact h.late.same_at g.late hr _

end BinTrip

end AH.Census.Group.Heat.Motion.Passage
