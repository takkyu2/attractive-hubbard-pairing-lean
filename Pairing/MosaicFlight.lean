module

public import Pairing.MosaicTiming
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging real exits with the reserved stations of the three-bin partition -/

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
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "𝕰₆" => (Parcel.home (𝑎₅ B c))
local notation "𝕱₆" => (fun _ : ↥(𝑎₅ B c) => ())
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒯₉" => (F.Timing δ t U μ β ν η H D₀ R₀ b' j₁ j₂ K L' h' a m' k' Z₁)
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝒲₉" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B x))
local notation "𝒳₉" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved V 𝒲₉
local notation "𝒱₉" => (rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B c))
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection
local notation "𝑎₈" => 𝑎₅ (r+pad m+1)
local notation "𝒞₉" => roaming 𝕰₆ I 𝕱₆ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ (𝑎₅ r c) (𝑎₅ (r+pad m) c)
local notation "𝒲₈" => (Trio.candidates j₁ j₂)
local notation "𝑝₈" => Real.exp (-(200*(m:ℝ)))
local notation "𝑑₈" => (dt N₆*τ₆)
local notation "𝛺₈" => (dt N₆*(β*U/2))
local notation "𝑢₈" => (widthBound 𝑑₄ w (r+pad m+1)+F.strips k' ≤ Z₁)
local notation "𝒥₈" => (F.strips k' ≤ j)
local notation "ℌ₈" => (rimMax 𝑑₄ M j)
local notation "𝒜₈" => (𝑎₅ B c)
local notation "𝜅₈" => (fun s => ((1+6*η)^K * Real.exp (ν*H + walkError 𝑑₄ 1 M K s H η R₀ (L'*𝑑₈) (dilate t U) 𝛺₈)))
local notation "ℱ₈" => (FlightCover δ t U μ β H i G M K L' a k' Z₁ m' 𝒮₉ 𝒜₈ 𝒟₉ 𝒲₈ 𝑝₈)

set_option maxHeartbeats 1100000 in
theorem exit_cover (h : 𝑮₅) (z : 𝒯₉) (h₀ : Buffer m w) (hH : H ≤ 8*(w:ℝ)^2)
    (hm : ∀ c, (𝑎₅ B c).card ≤ M) (ha : a+2 ≤ 4*w) (hb : r+pad m+1+1 ≤ B)
    (hv : F.rows V₆ ⊆ V) (hw : 𝑢₈) (hj : 𝒥₈)
    (hp : ∀ s ≤ ℌ₈, 𝜅₈ s ≤ Real.exp m) :
    ℱ₈ (univ.filter (fun T => ¬obstruction 𝒳₉ T c ∧ 𝒞₉ T)) := by
  have hs := z.survey (e := 𝕰₆) i (home_width (hm c))
  let _ : Nonempty ↥𝒜₈ := (A.area_live G o h A.measure B c).to_subtype
  let b := fun l : ↥𝒲₈ => l.val.1.1
  let e₁ := fun l : ↥𝒲₈ => l.val.2.1
  let s := fun l => F.cut (b l) false
  let u := fun l => F.cut (e₁ l) true
  have hh (l : ↥𝒲₈) : j₁ ≤ b l ∧ b l ≤ e₁ l ∧ e₁ l ≤ j₂ :=
    ⟨(Trio.crosses (z := l)).2.2.1,(Trio.crosses (z := l)).2.2.2.1.le,
      (Trio.crosses (z := l)).2.2.2.2⟩
  have he (T) (hT : T ∈ univ.filter (fun T => ¬obstruction 𝒳₉ T c ∧ 𝒞₉ T)) := A.equipped o G ((mem_filter.mp hT).2.1)
  refine hs.buffered_loss (c := ()) (V := 𝒜₈) (fun v _ => v.property) A o
    (s := s) (l := u) (z' := u) (α := fun l => (b l,some false))
    (ω := fun l => (e₁ l,some true)) (θ' := fun l => F.ratio (b l) (e₁ l))
    (W₁ := fun l => slab m' k' (s l).val ((u l).val+2*V₆) (𝑎₈ c))
    (W₂ := fun _ => 𝒱₉) (U₀ := fun l => Trio.between (b l) (e₁ l))
    (u := c) (d'' := d) (r₀ := r) (R := R₀)
    h A.measure (fun _ _ => le_rfl) h₀ hH (area_mono (by omega))
    ?_ F.adjacent ?_ z.ticks (fun _ => F.covers _ _) z.extra
    (fun l => F.part_bound (hh l).2.1 z.residual) ?_ ?_ ?_ ?_ (fun _ hT => (mem_filter.mp hT).2.2)
  · intro l
    exact A.visible_span o G h z hw (hh l).1 (hh l).2.2 (F.across (hh l).2.1) le_rfl
  · exact fun l heq => (Trio.crosses (z := l)).2.2.2.1.ne (congrArg Prod.fst heq)
  · intro l
    have ht := z.bounds.ht
    have hβ := z.bounds.hβ
    have hU := z.bounds.hu
    have hτ : 0 ≤ τ₆ := by unfold scale; positivity
    have he' := (partTime.le_full F.partition (Trio.between (b l) (e₁ l)) hτ).trans z.bounds.hS
    refine le_trans ?_ (hp _ (A.rim_bound (m' := m') o G hm hj c))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_left he' z.bounds.hn) _)) (by have := z.accuracy; positivity)
  · exact fun T hT => ⟨z.bounds.hsim,F.partition.1,(he T hT).seen.clean.read⟩
  · exact fun T hT _ hx _ hy ho hl' hr' => F.includes (he T hT).still hx hy ho hl' hr'
  · intro T hT l
    exact A.monitored o G h z (mem_filter.mp hT).2.1 (hm c) ha hb (hh l).1 (hh l).2.2
      (hh l).2.1 hv (hv (F.has_cut ..))

end Atlas

end AH.Mosaic
