module

public import Pairing.SeasonCutoff
public import Pairing.SeasonAcross
public import Pairing.TrioCadence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realize all recording inputs on the same physical grid -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Fibre.Lane Label Wick.Clock

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable {P : Design I K} (V : P.Dilute H ξ ν)

namespace Dilute

variable {V} (S : V.Schedule i) {x : ℝ}

namespace Schedule

variable {X C E : Type} [Fintype X] [AddCommGroup X] [Fintype C] [Fintype E] {δ : I → X}
    {l n D J k' L' h' j : ℕ} {d ρ : C → C → ℕ} {u v : E → C}
    {G : Spectral.Grid δ (AH.side l)} {A₀ : Atlas I C n d}

structure Large (S : V.Schedule i) (X : Type) [Fintype X] (l : ℕ) : Prop where
  space : V.count+S.B ≤ Fintype.card X
  length : 2*(P.R*V.σ) ≤ AH.side l
  cells : 16*(4*V.w) ≤ AH.side l

structure Streets (d : C → C → ℕ) (u v : E → C) : Prop where
  edges : ∀ e, d (u e) (v e) ≤ 3
  degree : ∀ z c, Finset.card (univ.filter fun e => endCell u v e z = c) ≤ 7^4

variable {S} {p₀ : ℕ} {F : Trio j p₀} {j₁ j₂ : Fin p₀}

set_option maxHeartbeats 2400000 in
omit [Fintype C] in
theorem recording (hc : S.Costs t U x) (hf : V.fees S.B S.q t U β j)
    (hl : S.Large X l) (hv : Streets d u v) (hd : ∀ c c', d c c'+1 < D)
    (hy : Trio.Focus j₁ j₂ S.q)
    (ht : F.Timing δ t U μ β ν (V.time S.B) (Trio.schedule V.A) (Trio.bottom S.q S.W)
      8 256 j₁ j₂ S.B L' h' 300 m' k' V.depth) :
    Recording
      (j₁ := j₁) (j₂ := j₂) (q' := S.q) (F := F) (δ := δ) (t := t)
      (U := U) (μ := μ) (β := β) (ν := ν) (η := V.time S.B) (A' := V.A)
      (W' := S.W) (K := S.B) (L' := L') (h' := h') (m' := m') (k' := k')
      (w := V.w) (r := P.radius) (m := V.m) (σ := V.σ) (D₈ := P.D) (K₃ := K)
      (v := P.v) (u₈ := 2) (p₈ := samplePrice ξ) (C₈ := P.C) (H₈ := P.R) (b₄ := P.b)
      (w₈ := 4) (r₈ := P.s) (r₅ := P.outer) (r₉ := P.belt) (r₇ := 2*P.s) (l := l)
      (k₉ := 1) (ε₉ := P.discount H ξ) (Z₈ := P.envelope V.w V.σ) (d := d) (src₉ := u) (dst₉ := v)
      (d₇ := 3) (N₈ := 7^4) (k₈ := P.span) (H := H) (N₇ := P.population H) (u₇ := P.contact H ξ)
      (q₅ := P.margin H ξ) (n' := j) (q₆ := x) (D₉ := D) := by
  have hs := V.season.large
  have hw := V.season.small
  have he := V.season.span
  have hp := zero_lt_one.trans_le hs
  have h₁ := P.positive
  have h₂ := mul_lt_mul_of_pos_right P.ceiling hp
  rw [mul_assoc] at h₂
  have hvol := hc.volume
  rw [Nat.cast_add,Nat.cast_one] at hvol
  exact ⟨hy,ht,V.prepared.outlook,P.positive_D,P.positive_R,
    mul_le_mul_of_nonneg_right P.original hp.le,h₂,P.wide he,P.reach hs hw,P.residual hs hw,
    P.narrow,P.scanning hs hw,le_rfl,P.covered hs hw,rfl,by omega,rfl,by omega,
    V.prepared.padded,S.small,hl.space,hl.length,S.sizes.cadence,S.motion,V.prepared.roomy,
    le_rfl,P.extend_box hs he,V.prepared.cap,hv.edges,hv.degree,le_rfl,P.lanes,le_rfl,le_rfl,
    le_rfl,(P.discount_pos H hc.pos).le,P.cheap H ξ,(P.contact_pos H hc.pos).le,
    P.afford H hc.pos,hc.prices,hf,le_trans (by norm_num) hc.screen.floor,hvol,
    hc.screen.pos.le,hc.screen.small,hc.draw,hd⟩

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
