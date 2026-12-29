module

public import Pairing.AxisRefine
public import Pairing.AxisEdges
public import Pairing.SeasonSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The microscopic stiffness lower bound with the explicit opposite-spin remainder -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Fibre.Lane

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design.Dilute.Schedule

variable {B : Type} [Fintype B] {n : ℕ}
    {d : B × QXY.Site n → B × QXY.Site n → ℕ}
local notation "𝒰" => (Stack.lift B (@Prod.fst (QXY.Site n) Bool))
local notation "𝒱" => (Stack.lift B (@QXY.tip n))

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X} {l : ℕ}
    {G : Spectral.Grid δ (AH.side l)} {A₀ : Atlas I (B × QXY.Site n) n d}
    {P : Design I K} {V : P.Dilute H Veil.planar ν} [NeZero V.w]
    {S : V.Schedule i} {b : ℝ}
local notation "𝒳" => (AH.side l)
local notation "𝒴" => (Fintype.card B:ℝ)

theorem Supply.axis_current (h : S.Supply G A₀ t U μ β)
    (R : Plate.Rates P.fraction P.ratio) (hR : R.H = H) (hH : 1 ≤ H)
    (hβ : 0 < β) (hb : 0 < b) (hs : S.Steady t U l)
    (hv : (Fintype.card X:ℝ) ≤ 𝒴*b*(𝒳:ℝ)^2)
    (hd : ∀ j x y, d (j,x) (j,y) = dist x y)
    (hi : ∀ c, A₀.view c i = c.2.1) :
    ∃ᶠ j in atTop, Edition.current_bound δ t U μ β i j (Torque.gain b β) := by
  have hg : Streets d 𝒰 𝒱 := ⟨along_layer hd,fun z c => by
    refine le_trans (card_le_card ?_) (layer_degree (B := B) (n := n) z c)
    intro e he
    simpa only [mem_filter] using he⟩
  have hmesh : Mesh 𝒳 n (4*V.w) := by
    obtain ⟨_,_,hh⟩ := h.meshes
    obtain ⟨_,_,_,_,_,hr⟩ := Filter.Frequently.exists (hh 0)
    exact hr.mesh
  have hc := chart_first A₀ i hi G hmesh
  refine (h.measured hg hc hs).mono ?_
  rintro j ⟨s,z,Y,Ω,hY,hΩ,D₀,he,F,hF⟩
  obtain ⟨R',hr⟩ := align_rates R (P.fraction_cancel z)
  exact he.current hβ hb hv R' (hr.trans hR) (P.population_bound hH)
    (fun j x y => (hd j x y).ge) (by unfold watchMetric; split <;> simp) F hF

theorem Supply.response (h : S.Supply G A₀ t U μ β)
    (R : Plate.Rates P.fraction P.ratio) (hR : R.H = H) (hH : 1 ≤ H)
    (hw : Window t U ν β) (hb : 0 < b) (hs : S.Steady t U l)
    (hv : (Fintype.card X:ℝ) ≤ 𝒴*b*(𝒳:ℝ)^2)
    (hd : ∀ j x y, d (j,x) (j,y) = dist x y)
    (hi : ∀ c, A₀.view c i = c.2.1)
    (hδ : Simple δ) (hμ : μ = chem (Fintype.card I) t U ν) :
    Torque.gain b β - 65536 * AH.scale t U * (𝒳:ℝ)^(Fintype.card I) * (1/2:ℝ)^𝒳 ≤
      stiffness δ t U μ β i 𝒳 := by
  apply Edition.stiffness_lower G hδ P.dim hw hμ
  exact h.axis_current R hR hH (hw.cold P.dim).hβ hb hs hv hd hi

end Design.Dilute.Schedule

end AH.Mosaic.Atlas
