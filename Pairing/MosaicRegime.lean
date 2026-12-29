module

public import Pairing.MosaicPhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical scale assumptions for the simultaneous confinement test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

def budget (d w B : ℕ) := 1*(2*B+1)^4*(2*(4*w))^d + 1
def targetPrice (p : ℝ) (B : ℕ) := min 1 (tighten p^(B+10)/8)

structure Regime (m w r A : ℕ) (ν p : ℝ) : Prop where
  buffer : Buffer m w
  time : Trio.schedule A ≤ 8*(w:ℝ)^2
  cold : ν*Trio.schedule A+97 ≤ (m:ℝ)
  space : 300+2 ≤ 4*w
  room : bulk 1 (r+2+1)*(m:ℝ)^2 ≤ Real.exp m
  price : 0 < p
  exits : 4*Real.exp (-(m:ℝ)) ≤ tighten p^(r+pad m+1+1+1)
  active : 0 < A

omit [Fintype X] [Fintype I] [NeZero w] [AddCommGroup X] in
theorem target_spec (hp : 0 < p) (B : ℕ) :
    0 < targetPrice p B ∧ targetPrice p B ≤ 1 ∧ 8*targetPrice p B ≤ tighten p^(B+10) := by
  have ht : 0 < tighten p := by unfold tighten; positivity
  exact ⟨lt_min one_pos (by positivity),min_le_left ..,by
    linarith only [show targetPrice p B ≤ tighten p^(B+10)/8 from min_le_right ..]⟩

local notation "𝘍₂" => (budget 𝑑₄ w B₉)

theorem area_budget [Fintype C] (h : 𝑮₅) (hg : Growth d 1) (x : C) :
    (𝑎₅ B₉ x).card ≤ 𝘍₂ :=
  (A.area_le G o h hg B₉ x).trans (Nat.le_succ _)

omit [Fintype X] [Fintype I] [NeZero w] [AddCommGroup X] in
theorem eventual_regime (K₃ v : ℝ) (r : ℕ) (hp : 0 < p) (hv : v ≤ 1/8) :
    ∀ᶠ m in atTop, ∀ ν, Coupled K₃ ν v m →
      Regime m (4*(4*cell K₃ ν)) r (Trio.blockUnits (4*(4*cell K₃ ν)) (v*((4*(4*cell K₃ ν):ℕ):ℝ))) ν p := by
  have ht : 0 < tighten p := by unfold tighten; positivity
  filter_upwards [nat_event 32,exp_event v⁻¹,nat_event (8*(256*(K₃+1)^2)+97),
    pow_event (bulk 1 (r+2+1)) 2,physical_window ht 4 (((r+2:ℕ):ℝ)+66) 0]
      with m hm he hn hb hq ν hc
  let w := (4*(4*cell K₃ ν):ℕ)
  have h₁ := buffer_ready hc.window hc.pos (by linarith only [hv]) hm he
  have h₂ := Trio.block_budget (w := w) hc.window.big
    (by linarith only [mul_le_mul_of_nonneg_right hv hc.scale.le])
  refine ⟨h₁,h₂,?_,?_,hb,hp,?_,(Trio.block_units w hc.window.big).1⟩
  · linarith only [hn,hc.upper,mul_le_mul_of_nonneg_left h₂ hc.cold.pos.le]
  · have h₃ := hc.window.1.trans (mul_le_of_le_one_left hc.scale.le (by linarith only [hv]))
    have h₄ : (302:ℝ) ≤ 4*w := by
      linarith only [Real.add_one_le_exp (4*(m:ℝ)),hm,h₃]
    exact_mod_cast h₄
  · have h₅ := hq _ (pad_bound h₁.unit (r+2))
    rw [pow_zero,mul_one,show r+2+pad m = r+pad m+1+1 by omega] at h₅
    exact h₅

end Atlas

end AH.Mosaic
