module

public import Pairing.MenuToll
public import Pairing.MenuFull
public import Pairing.Corridor

/-! # One site-indexed menu serves all windows large enough for solo paths -/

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

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}
variable {e₁ : J ↪ X} {S₁ : Finset (Coord n)} {t β : ℝ} {h : ℕ}
    {Y₀ : Type} {F₁ : J → Y₀} {d₁ : Y₀}
local notation "𝙌" => scanDial (Embedding.refl X) S₁ T' t β h
local notation "𝙍" => scanDial e₁ S₁ T t β h
variable {S₂ : Finset (Coord n)} {allow : X → X → Option Bool → Prop}
local notation "𝙘" => reachSize σ D H

def fullMenu (A : B → Bin n) (A' : C → Bin n) (S₁ S₂ : Finset (Coord n))
    (T' : Record X (side n)) (p : Bool → X) (u : B → ℝ) (u' : C → ℝ) (t β : ℝ) (h : ℕ)
    (allow : X → X → Option Bool → Prop) : RouteMenu A A' X X X :=
  ⟨p,u,u',fun _ => scanDial (Embedding.refl X) S₁ T' t β h,
    fun _ => scanDial (Embedding.refl X) S₂ T' t β h,allow⟩

omit [Fintype X] in
theorem scan_solo [Nonempty X] (hc : sameClock T' T) (hd : Layout S₁ A)
    (hu : ∀ b, 0 ≤ u b) (ht : 0 < ∑ b, u b)
    (hx : inBox g (D*σ) (x-y))
    (he : ∀ z, inBox g 𝙘 (z-y) → z ∈ Set.range e₁)
    (hw : soloWord I A u m σ D H w₀) : SameDial A δ u η 𝙌 𝙍 x w₀ := by
  apply full_dial (F₁ := fun _ => ()) (d₁ := ()) hc hd
  apply along g hw hu ht hx (le_refl 𝙘)
  intro z hz
  obtain ⟨j,hj⟩ := he z hz
  exact ⟨j,hj,rfl⟩

local notation "𝙗" => fullMenu A A' S₁ S₂ T' R.mid R.u R.u' t β h allow

omit [Fintype X] in
theorem fullMenu.matches [Nonempty X] (hc : sameClock T' T) (hd : Layout S₁ A)
    (hd' : Layout S₂ A') (hu : 0 < ∑ b, R.u b) (hu' : 0 < ∑ b, R.u' b)
    (hD : 0 ≤ D*σ)
    (hx : ∀ i l, ∃ e : J ↪ X, R.a i l = scanDial e S₁ T t β h ∧
      ∀ z, inBox g 𝙘 (z - R.x i) → z ∈ Set.range e)
    (hy : ∀ i l, ∃ e : J' ↪ X, R.a' i l = scanDial e S₂ T t β h ∧
      ∀ z, inBox g 𝙘 (z - R.y l.y) → z ∈ Set.range e)
    (hp : ∀ i l, allow (R.x i) (R.y l.y) l.s ↔ R.board.permit i l) :
    RouteMenu.Matches 𝙗 R m σ D H η := by
  refine ⟨rfl,rfl,rfl,?_,?_,hp⟩
  · intro i l w hw
    obtain ⟨e,he,hz⟩ := hx i l
    rw [he]
    exact scan_solo hc hd R.time hu (still g hD _) hz hw
  intro i l x w hy' hw
  obtain ⟨e,he,hz⟩ := hy i l
  rw [he]
  have hk : inBox g (D*σ) (x - R.y l.y) := by
    rw [← neg_sub,← hy']
    exact (solo.last g hw).neg g
  exact scan_solo hc hd' R.time' hu' hk hz hw

end Passage
end AH.Census.Group.Heat.Motion
