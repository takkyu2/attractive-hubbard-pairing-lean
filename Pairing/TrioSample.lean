module

public import Pairing.TrioPaid
public import Pairing.ParcelUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized record estimates and both scan prices on one time mesh -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Sweep.Beacon Sweep.Panel Filter Topology

variable {d M K A k s L n m : ℕ} {H η R z y x ν t U β ε : ℝ}
local notation "Y₆" => dilate t U

variable {q W a Z h : ℕ} {b' : ℝ}

open Spectral
variable {X I C : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype C]
    {δ : I → X} {μ r ξ : ℝ} {B B₀ B₁ l N b : ℕ} {i : I} {G : Grid δ (side l)}
    {V : C → Finset X}
local notation "𝔐₀" => (schedule A)
local notation "𝔑₀" => (periods A q)
local notation "𝔇₀" => (bottom q W)
local notation "𝔗₀" => (Slot 𝔑₀)
local notation "𝑑₅" => Fintype.card I
local notation "𝑪₅" => (Conditions δ t U μ β ν η b' q W a Z m)

structure Sampled (δ : I → X) (V : C → Finset X) (t U μ β η r : ℝ) (i : I)
    (G : Grid δ (side l)) (A K q W M B₀ B₁ m N : ℕ) : Prop where
  fine : Almost X t U β m N
  mass : ScaledMass δ t U μ β i N
  stage : ∀ j, N = j+j → stageBudget δ t U μ β i N
  prices : Paid (Fintype.card I) M K B₁ (schedule A) η (dilate t U) (dt N*(β*U/2))
  parcels : Parcel.Simultaneous δ V t U μ β η (schedule A) (bottom q W) r i G K B₀ B₁ m N
    (Slot (periods A q))

omit [Fintype C] in
theorem sampled (hc : 𝑪₅)
    (hη : η*𝔐₀ ≤ 1)
    (hw : fixedFee 𝑑₅ 0 M K 𝔐₀ η ≤ 1/3 ∧ fixedFee 𝑑₅ 1 M K 𝔐₀ η ≤ 1/3)
    (hd : ∀ s ≤ B₁, pulseFee 𝑑₅ 0 M K s 𝔐₀ Y₆ ≤ 1/3 ∧
      pulseFee 𝑑₅ 1 M K s 𝔐₀ Y₆ ≤ 1/3)
    (hp : ∀ᶠ N in atTop, Parcel.Simultaneous δ V t U μ β η 𝔐₀ 𝔇₀ r i G K B₀ B₁ m N 𝔗₀) :
    ∀ᶠ N in atTop, Sampled δ V t U μ β η r i G A K q W M B₀ B₁ m N := by
  have hy : 1 ≤ Y₆ := (by norm_num : (1:ℝ) ≤ 1024).trans hc.lower.base
  filter_upwards [fine_mesh X m hc.pair hc.temp hy,normal_law δ t μ i hc.pair hc.temp,
    stage_budget δ t U μ β i,mesh_price 𝑑₅ M 𝔐₀ U β,hp] with N hn hm hs he hh
  exact ⟨hn,hm,hs,⟨hc.pos,hc.error,hη,hw,hd,he⟩,hh⟩

theorem chemical (i : I) (ht : 0 < t) (hU : 0 < U)
    (hv : ν ≤ 1) (hμ : μ = chem 𝑑₅ t U ν) : μ+U/2 ≤ 0 := by
  have hd : 1 ≤ (𝑑₅:ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
  have he : ν-4*𝑑₅ ≤ 0 := by linarith only [hv,hd]
  rw [hμ,chem,neg_div,neg_add_eq_sub,sub_add_cancel]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg he (by unfold scale; positivity)) (by norm_num)

end AH.Census.Group.Trio
