module

public import Pairing.GuardScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pair gas field in each exchange-time bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

variable [Fintype B] [Fintype J] {ν τ E D₀ : ℝ} {M : ℕ}
local notation "d₀" => Fintype.card I
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)

def number (F : J → C) (c : C) (u : Bits J) (Δ : ℝ) :=
  ∑ j ∈ sites F c, if u j then Δ else 0

def contrast (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (u : Bits J) (Δ : ℝ) :=
  ∑ j ∈ sites F c, ∑ k ∈ sites F c, if nextTo δ (e j) (e k) then
    (if u j = false ∧ u k = true then Δ else 0) else 0

def gas (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (u : Bits J) (ν Δ : ℝ) :=
  (ν-4*Fintype.card I)*number F c u Δ + contrast e δ F c u Δ

def costFactor (d M : ℕ) := (1+4*(d:ℝ))*M + M*M

theorem factor_nn (d M : ℕ) : 0 ≤ costFactor d M := by unfold costFactor; positivity

omit [Fintype J] in
theorem cost_nn (F : J → C) (c : C) (b : Bin n) (R : Tape n J) (hτ : 0 ≤ τ) :
    0 ≤ costBin F c b R τ := by
  unfold costBin duration dt
  split <;> positivity

/-- Clock and counting assumptions used by the static exponent. There is
no restriction here on the number of distinct switches in the same bin. -/
structure Metered (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (K L h : ℕ) (t U β η : ℝ) : Prop where
  pins : ∀ i, frequent F c (D i) (projected e S T) L
  count : (moving F c D (projected e S T)).card ≤ K
  loss : (occupiedSteps T).card ≤ L
  rates : ∀ i {j k}, F j = c → F k = c → j ≠ k →
    |dt (side n)*(β*U/2)*Renewal.power (hits (D i) (projected e S T) j k) - (D i).len| <
      3*η*(D i).len
  live : ∀ i {j k}, F j = c → F k = c → j ≠ k →
    |liveMass T (D i) (projected e S T) j k t β h - duration (D i).indices (β*scale t U)| <
      6*η*duration (D i).indices (β*scale t U)

omit [Fintype X] [Fintype I] [Fintype J] in
theorem Prepared.metered (g : Prepared e δ F c S D T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hη : 0 < η) (he : η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h) :
    Metered e F c S D T K L h t U β η :=
  ⟨g.clean.read.pins,g.clean.read.count,pins_le hg g.loss he,g.clean.rates,
    g.live_rates ht hβ hU hη he hg⟩

section
variable (g : Metered e F c S D T K L h t U β η)
  (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
  (hη : 0 < η)
  (hw : Group.width F M) (hd : Simple δ) (hf : Fine D₀ η (dilate t U))
  (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)

include g ht hU hβ hn hv hη hw hd hf hg

theorem Metered.bin_field (i : B) (hb : Straight (D i)) (hs : (D i).indices ⊆ S)
    (hl : D₀ ≤ duration (D i).indices τ₀) (u : Bits J) (hu : readsWhenStill F c (D i) Φ u) :
    |observed e δ F c S T L t U β ν (D i) -
      gas e δ F c u ν (duration (D i).indices τ₀)| ≤
      costFactor d₀ M * (8*η*duration (D i).indices τ₀ + costBin F c (D i) Φ τ₀) := by
  let Δ := duration (D i).indices τ₀
  let f := 8*η*Δ + costBin F c (D i) Φ τ₀
  have hτ : 0 ≤ τ₀ := by unfold scale; positivity
  have hc := cost_nn F c (D i) Φ hτ
  have hΔ : 0 ≤ Δ := by unfold Δ duration dt; positivity
  have hp : 0 ≤ f := by unfold f; positivity
  have hm : (sites F c).card ≤ M := hw c
  have hfr := g.pins i
  obtain ⟨h₁,h₂⟩ := hf.boundary ht hU hβ hη hg hl
  have h₃ : |countedSite e I F c S T L τ₀ (D i) - number F c u Δ| ≤ M*f := by
    unfold countedSite number
    refine uniform_sum hm hp ?_
    intro j hj
    have hh := density_one I hb hs hfr (mem_filter.mp hj).2 g.loss hτ hu
    refine hh.trans (add_le_add ?_ le_rfl)
    exact h₁.trans (by unfold Δ at hΔ; linarith only [mul_nonneg hη.le hΔ])
  have h₄ : |countedEdge e δ F c S T L t β (D i) - contrast e δ F c u Δ| ≤ M*(M*f) := by
    unfold countedEdge contrast
    refine uniform_sum hm (by positivity) ?_
    intro j hj
    refine uniform_sum hm hp ?_
    intro k hk
    by_cases he' : nextTo δ (e j) (e k)
    · rw [ite_eq_left he',ite_eq_left he']
      obtain ⟨a,ha,hb'⟩ := he'
      have hne : j ≠ k := fun h => Strong.arc_distinct hd a (hb'.symm.trans ((congrArg e h).symm.trans ha))
      have h₅ := (mem_filter.mp hj).2
      have h₆ := (mem_filter.mp hk).2
      have hx := g.live i h₅ h₆ hne
      apply (ordered_exchange I hb hs hfr h₅ h₆ ht hU hβ hη (g.rates i h₅ h₆ hne) hx hu).trans
      unfold f Δ
      exact add_le_add (by linarith only [h₂]) le_rfl
    simp only [ite_eq_right he',sub_self,abs_zero,hp]
  rw [observed,gas,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (abs_field d₀ hn hv) h₃ (abs_nonneg _) (by positivity))
    h₄).trans_eq (by unfold costFactor f Δ; ring)

end

variable (g : Prepared e δ F c S D T K L h t U β η)
  (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
  (hη : 0 < η) (he : η ≤ 1/2)
  (hw : Group.width F M) (hd : Simple δ) (hf : Fine D₀ η (dilate t U))
  (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)

include g ht hU hβ hn hv hη he hw hd hf hg

theorem Prepared.bin_field (i : B) (hb : Straight (D i)) (hs : (D i).indices ⊆ S)
    (hl : D₀ ≤ duration (D i).indices τ₀) (u : Bits J) (hu : readsWhenStill F c (D i) Φ u) :
    |observed e δ F c S T L t U β ν (D i) -
      gas e δ F c u ν (duration (D i).indices τ₀)| ≤
      costFactor d₀ M * (8*η*duration (D i).indices τ₀ + costBin F c (D i) Φ τ₀) :=
  (g.metered ht hU hβ hη (by linarith only [he]) hg).bin_field ht hU hβ hn hv hη hw hd hf hg
    i hb hs hl u hu

end AH.Census.Group
