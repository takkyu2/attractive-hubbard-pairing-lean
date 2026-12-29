module

public import Pairing.RawExterior

/-! # Testing actual records against individual timed routes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {T T' : Record X (side n)} {test : X → X → Option Bool → Route X I A A' → Prop}
    {mode : Option Bool} {t : Trip X B C I}
local notation "𝙋" => BinTrip δ (first A) (first A') (recorded I T A) (recorded I T A') p

def pinCheck (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (T : Record X (side n))
    (test : X → X → Option Bool → Route X I A A' → Prop) : PinTest X I B C :=
  fun x y s t F G => ∃ z : Windows2 A A' t,
    test x y s ⟨t,z⟩ ∧ F = soloPins A δ T x t.2.2.1 z.1 ∧
      G = soloPins A' δ T t.2.1 t.2.2.2 z.2

open Table.Recorder
structure ShownRow (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (p : Bool → X)
    (test : X → X → Option Bool → Route X I A A' → Prop)
    (x y : X) (s : Option Bool) (v : Route X I A A') : Prop where
  step : BinTrip δ (first A) (first A') (recorded I T A) (recorded I T A') p x y s v.1
  accept : test x y s v
  left : rowPins A δ T x v.1.2.2.1 = soloPins A δ T x v.1.2.2.1 v.2.1
  right : rowPins A' δ T v.1.2.1 v.1.2.2.2 = soloPins A' δ T v.1.2.1 v.1.2.2.2 v.2.2

local notation "𝙏" => pinCheck A A' δ T' test

local notation "𝙍" => ShownRow A A' δ T p test

omit [Fintype X] [Fintype I] in
theorem pinCheck.individual (hc : sameClock T T') (h : test x y s v) :
    Table.Recorder.individual 𝙏 T δ x y s v :=
  ⟨v.2,h,solo_same hc,solo_same hc⟩

theorem ShownRow.checked (hc : sameClock T T') (h : 𝙍 x y s v) :
    inspect A A' δ 𝙏 T x y s v.1 :=
  ⟨v.2,h.accept,h.left.trans (solo_same hc),h.right.trans (solo_same hc)⟩

theorem pinCheck.read (hc : sameClock T T') (h : 𝙋 x y s t)
    (h' : inspect A A' δ 𝙏 T x y s t) :
    ∃ z : Windows2 A A' t, 𝙍 x y s ⟨t,z⟩ := by
  obtain ⟨z,h₁,h₂,h₃⟩ := h'
  exact ⟨z,h,h₁,h₂.trans (solo_same hc).symm,h₃.trans (solo_same hc).symm⟩

theorem pinCheck.closed (hc : sameClock T T') :
    enrolled A A' δ p 𝙏 none T x ↔ ∃ y v, 𝙍 x y none v := by
  constructor
  · rintro ⟨y,s,t,h,h',he⟩
    obtain rfl : s = none := he.elim id id
    obtain ⟨z,hz⟩ := pinCheck.read hc h h'
    exact ⟨y,⟨t,z⟩,hz⟩
  rintro ⟨y,v,hv⟩
  exact ⟨y,none,v.1,hv.step,hv.checked hc,.inl rfl⟩

end Passage
end AH.Census.Group.Heat.Motion
