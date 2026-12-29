module

public import Pairing.SeasonCertificate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cofinal refinement with screening for every projection -/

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

variable {o : X} {p : Bool → X}

variable {S} [NeZero V.w]

def Refining (S : V.Schedule i) (G : Spectral.Grid δ (AH.side l)) (A₀ : Atlas I C n d)
    (t U μ β : ℝ) (m' R : ℕ) :=
  ∃ᶠ j in atTop, ∃ k' L' h', R+1 ∣ k' ∧ S.Built G A₀ t U μ β m' j k' L' h'

theorem samples (hc : S.Costs t U x) (hl : S.Large X l) (hv : Streets d u v)
    (hs : ∀ b, ¬Photo.adjacent δ (p (!b)) (p b))
    (h₁ : ∀ c c', ρ c c' ≤ watchMetric I d c c')
    (h₂ : ∀ c c', ρ c c' ≤ Veil.route d (A₀.locate G o (4*V.w) ∘ p) c c')
    (h : S.Refining G A₀ t U μ β m' N) :
    ∃ᶠ j in atTop, (∃ k', N+1 ∣ k' ∧ AH.side j = AH.side m'*k') ∧
      V.Certificate G A₀ i t U μ β u v o p ρ j := by
  obtain ⟨j,k,L,r,_,h₀⟩ := Filter.Frequently.exists h
  let D := (univ : Finset (C × C)).sup (fun e => d e.1 e.2)+2
  have hd : ∀ c c', d c c'+1 < D := by
    intro c c'
    have he := Finset.le_sup (s := univ) (f := fun e : C × C => d e.1 e.2) (mem_univ (c,c'))
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le he)
  have hx := pow_pos hc.screen.pos D
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/x^D)
  have he : 1 ≤ x^D*(J:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hx).mp hJ.le
  let : NeZero J := ⟨(Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 1/x^D).trans hJ)).ne'⟩
  have ha := Run.across (ξ := ξ) (D₉ := D) (J₅ := J) A₀ G h₀ hc.screen he
  have hb := hc.refine h₀.conditions.pair h₀.conditions.temp
  refine (Filter.Frequently.and_eventually h (ha.and hb)).mono ?_
  rintro j ⟨⟨k,L,r,hk,hr⟩,hs₁,hs₂⟩
  exact ⟨⟨k,hk,hr.rows⟩,certify hc hs₂ hl hv hd hs h₁ h₂ hr hs₁⟩

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
