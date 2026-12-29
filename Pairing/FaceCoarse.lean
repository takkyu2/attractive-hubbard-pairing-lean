module

public import Pairing.FaceMarginal
public import Pairing.FaceThermal
import Mathlib.Tactic.Positivity

/-! # Marginal comparison with a projective test at any face -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Wire

open Filter Topology
open scoped Kronecker Matrix.Norms.Operator

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  {n m : ℕ} (a : Coord n)
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    (δ : I → X) (t U μ β : ℝ) (i : I) (P : Bits X → Prop)
    (T : Record X (side n))
local notation "𝒜" => portion a δ t U μ β i

variable [Fintype σ] [DecidableEq σ]

theorem coarse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (a : Coord n) (g : Coord n → Mark X → σ)
      (f : (Coord n → σ) → ℝ), N = side n → (∀ R, |f R| ≤ 1) →
    |(∑ T, f (readout g T) * (Records.mass U β T * (portion a δ t U μ β i P T)^2)) -
      ∑ R, f R * clip a (duplex P) (fun k =>
        ∑ q, if g k q = R k then raw δ t U μ β (dt (side n)) q else 0)| ≤ ε := by
  obtain ⟨b,hb,he,hf⟩ := comparison δ t U μ β i
  have hu := he.mul_const (traceNorm (Fock X) * ‖proj (duplex P)‖ * Real.exp b)
  rw [zero_mul] at hu
  filter_upwards [hf,hu.eventually (ge_mem_nhds hε)] with N hv hd n a g f hn h
  subst N
  have hk := (error a (duplex P) (Sweep.combined δ t U μ β i (dt (side n)))
    (raw δ t U μ β (dt (side n))) hb hv.1 hv.2 (f ∘ readout g) (fun _ => h _)).trans hd
  simp only [Function.comp_apply,doubled] at hk
  rw [← marginal,← Equiv.sum_comp ((zIndex n).arrowCongr (Equiv.refl (Mark X)))]
  simpa only [readout,tape,Function.comp_def,Equiv.arrowCongr_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply] using! hk

variable {J : Type} [Fintype J] (e : J ↪ X) (S : Finset (Coord n))
  (Q : Bits J → Prop)

def pull (e : J ↪ X) (Q : Bits J → Prop) (x : Bits X) := Q (x ∘ e)

def sample (f : Tape n J → ℝ) :=
  ∑ T, f (readout (shown e S) T) * (Records.mass U β T * (𝒜 (pull e Q) T)^2)

def tally (a : Coord n) (e : J ↪ X) (S : Finset (Coord n))
    (δ : I → X) (Q : Bits J → Prop) (r b l : ℝ) (f : Tape n J → ℝ) :=
  ∑ z : State J n, ∑ R, (if duplex Q (z a) then f R else 0) *
    ∏ i, ticket e S δ (z (i-1)) (z i) r b l (dt (side n)) i (R i)

end AH.Census.Face
