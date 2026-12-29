module

public import Pairing.ReadMatch
public import Pairing.ReadOwner
public import Pairing.ReadRow

/-! # Read a trajectory independently of the exterior used for its installation -/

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


structure Traceable (A : B → Bin n) (A' : C → Bin n) (δ : I → X)
    (T : Record X (side n)) (x y : X) (p : Bool → X) (s : Option Bool)
    (v : Route X I A A') : Prop where
  read : ReadRoute A A' δ T x y p s v
  start : SignedSteps A δ T x v.1.2.2.1 v.2.1
  finish : SignedSteps A' δ T v.1.2.1 v.1.2.2.2 v.2.2
  early : ∀ b, v.1.2.2.1 b ≠ none → Identifies δ T (A b) (beforeBin A δ x v.1.2.2.1 b)
  late : ∀ b, v.1.2.2.2 b ≠ none → Identifies δ T (A' b) (beforeBin A' δ v.1.2.1 v.1.2.2.2 b)

variable {s' : Option Bool} {y' : X} {T : Record X (side n)}

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem split_port (hp : Injective p) (hh : middle p x y s) (hh' : middle p x y' s')
    (ha : s = none → ∀ z, x ≠ p z) (ha' : s' = none → ∀ z, x ≠ p z) :
    s = s' ∧ y = y' := by
  cases s <;> cases s' <;> simp only [middle] at hh hh'
  · exact ⟨rfl,hh.symm.trans hh'⟩
  · exact (ha rfl _ hh'.1).elim
  · exact (ha' rfl _ hh.1).elim
  obtain rfl := hp (hh.1.symm.trans hh'.1)
  exact ⟨rfl,hh.2.trans hh'.2.symm⟩

theorem Traceable.matching (ht : Traceable A A' δ T x y p s v)
    (hu : Traceable A A' δ T x y' p s' v')
    (hs : Simple δ) (hp : Injective p)
    (ha : s = none → ∀ z, v.1.1 ≠ p z) (ha' : s' = none → ∀ z, v'.1.1 ≠ p z) :
    s = s' ∧ y = y' ∧ v = v' := by
  obtain ⟨⟨a,b,v,w⟩,t,u⟩ := v
  obtain ⟨⟨a',b',v',w'⟩,t',u'⟩ := v'
  obtain ⟨⟨h₁,h₂,hg,hl,hr⟩,hs₁,hs₂,he,hd⟩ := ht
  obtain ⟨⟨h₁',h₂',hg',hl',hr'⟩,hs₁',hs₂',_,_⟩ := hu
  dsimp only at *
  obtain ⟨rfl,h₀⟩ := hs₁.matching hs₁' h₁ h₁' hs he
  obtain rfl := eq_of_heq h₀
  have he' : a = a' := sub_left_inj.mp (hl.symm.trans hl')
  subst a'
  obtain ⟨rfl,rfl⟩ := split_port hp hg hg' ha ha'
  obtain ⟨rfl,h₀⟩ := hs₂.matching hs₂' h₂ h₂' hs hd
  obtain rfl := eq_of_heq h₀
  exact ⟨rfl,sub_left_inj.mp (hr.symm.trans hr'),rfl⟩

end Passage
end AH.Census.Group.Heat.Motion
