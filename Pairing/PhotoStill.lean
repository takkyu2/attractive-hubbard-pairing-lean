module

public import Pairing.PhotoInterval
public import Pairing.RingErase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Static observations allow arbitrary simultaneous moves on other sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}

local notation "ℱ" => film δ T T' A A'

local notation "𝓜" => Matched δ T T' M M' A A' L

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}
local notation "𝒜" => display e I F c S D T L

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

variable {N : ℕ}

variable {ι : Type} {E η D₀ : ℝ} {R : ℕ}
    {r : B → ℝ} {f : B → X → ℝ} {w : ι → B → X} {i : ι} {Z : Finset ι}

variable {a a' ε ε' : ℝ}

local notation "D₁" => (Empty.elim : Empty → Bin n)
local notation "𝒬" => display e I F c S D₁ T L
local notation "𝒬₂" => display e I F c S D₁ T' L
local notation "𝒫" => film δ T T' 𝒬 𝒬₂
local notation "Φ" => projected e S T
local notation "Φ₁" => projected e S T'

omit [Fintype X] [Fintype I] in
theorem static_scan (hd : Simple δ) : Scan e δ F c S D₁ T 0 L 0 := by
  refine ⟨hd,⟨fun i => i.elim,fun i => i.elim⟩,⟨fun i => i.elim,fun i => i.elim,?_⟩⟩
  simp [moving]

theorem Matched.static_crop (m : 𝓜) (hc : inspects e δ F c S T T') (hd : Simple δ) :
    Crop δ T T' L ℱ S 𝒫 := m.crop hc (static_scan hd) (static_scan hd)

theorem silent [Fintype J] (δ : I → X) (t U μ β : ℝ) :
    mainCost δ t U μ β T 𝒬 = mainCost δ t U μ β T 𝒜 := by
  rw [mainCost,mainCost]
  unfold display
  rw [← sum_time (I := I) (e := e) (F := F) (c := c) (S := S) (D := D₁) (T := T) (L := L),← sum_time (I := I) (e := e) (F := F) (c := c) (S := S) (D := D) (T := T) (L := L),
      ← sum_contact (I := I) (e := e) (F := F) (c := c) (S := S) (D := D₁) (T := T) (L := L) δ,← sum_contact (I := I) (e := e) (F := F) (c := c) (S := S) (D := D) (T := T) (L := L) δ]

variable [Fintype B]

omit [Fintype X] [AddCommGroup X] in
theorem transfer (p : Metered e F c S D T K L h t U β η) (hd : Layout S D)
    (g : sameClock T T') (hc : (moving F c D Φ₁).card ≤ K') :
    Metered e F c S D T' K' L h t U β η := by
  refine ⟨?_,hc,occupied g ▸ p.loss,?_,?_⟩
  · intro i j hj k hk
    obtain ⟨l,q,hl,hl',h₁⟩ := p.pins i j hj k hk
    obtain ⟨v,hv⟩ := (ring_iff (e := e) (hd.sub i) g j l).mp ⟨q,h₁⟩
    exact ⟨l,v,hl,hl',hv⟩
  · intro i j k hj hk hn
    have hq : hits (D i) Φ j k = hits (D i) Φ₁ j k := by
      have he : pairRing (D i) Φ j k = pairRing (D i) Φ₁ j k := by
        funext l
        simp only [pairRing,ring_iff (hd.sub i) g]
      rw [hits_clock,hits_clock,he]
    rw [← hq]
    exact p.rates i hj hk hn
  intro i j k hj hk hn
  rw [← same_price (hd.sub i) g]
  exact p.live i hj hk hn

end Photo
end AH.Census.Group
