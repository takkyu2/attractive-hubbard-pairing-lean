module

public import Pairing.TrioFine
public import Pairing.PricingSamples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All measurement and erasure clocks on a cofinal mesh including the cut angle -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "N₇" => side n

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ℓ₀" => (runLength A)
local notation "𝒱₀" => (denom q W)
local notation "𝒜₀" => (Sizes A K q W)
local notation "𝓑₀" => (schedule A)
local notation "𝔏₀" => (bottom q W)

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] {δ : I → X}
    {t₀ U β μ ν η b' : ℝ}
local notation "x₁" => (dt N₇*(β*U/2))
local notation "Y₁" => (dilate t₀ U)

structure Conditions (δ : I → X) (t U μ β ν η b' : ℝ) (q W a Z m : ℕ) : Prop where
  dim : Fintype.card I ≤ 3
  simple : Simple δ
  hop : 0 < t
  pair : 0 < U
  temp : 0 < β
  low : 0 ≤ ν
  high : ν ≤ 1
  center : μ = chem (Fintype.card I) t U ν
  below : μ+U/2 ≤ 0
  pos : 0 < η
  error : η ≤ 1/2
  space : 300 ≤ a
  base : 256 ≤ b'
  lower : Lower q W a Z η b' (dilate t U)
  slow : 1 ≤ β*scale t U/(side m:ℝ)
  fast : β*scale t U/(side m:ℝ) ≤ 4/3
  count : 8 ≤ q

theorem Conditions.scan (c : Conditions δ t₀ U μ β ν η b' q W a Z m)
    (s : 𝒜₀) (he : N₇ = side m*k) (hk : 0 < k) (hd : 𝒱₀ ∣ k)
    (hf : Almost X t₀ U β m N₇) (hb : b+ℓ₀*k ≤ N₇) :
    ∃ (F : Trio n (periods A q)) (i j : Fin (periods A q)),
      F.offset = b ∧ F.Aligned A K q W m k ∧ Focus i j q ∧
      (F.cut j true).val = (F.cut i false).val + 2*short (angle A q W m) N₇ ∧
      ∀ L h, GapScales x₁ Y₁ L h →
        F.Timing δ t₀ U μ β ν η 𝓑₀ 𝔏₀ 8 b' i j K L h a m k Z := by
  obtain ⟨F,h₁,z⟩ := s.make he hk hd hb
  obtain ⟨i,j,hij⟩ := z.aim
  exact ⟨F,i,j,h₁,z,hij,z.angle_gap hij,fun _ _ hg =>
    z.timing hij c.count c.dim c.simple c.hop c.pair c.temp c.low c.high c.center
      c.below c.pos c.error c.space c.base c.lower.base c.lower.height c.lower.fine
      c.lower.guard c.slow c.fast hf.1 (hf.2.1 _ he) hg⟩

theorem Sizes.mesh (s : 𝒜₀) (m R : ℕ) :
    ∃ᶠ n in atTop, ∃ k j, side n = j+j ∧ side n = side m*k ∧ 0 < k ∧
      𝒱₀ ∣ k ∧ R+1 ∣ k := by
  have hp := Nat.mul_pos s.denom_pos (Nat.succ_pos R)
  apply (Pricing.cofinal m (𝒱₀*(R+1)-1)).mono
  rintro n ⟨k,j,hj,hn,hk,h⟩
  rw [Nat.sub_add_cancel hp] at h
  exact ⟨k,j,hj,hn,hk,dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩

end AH.Census.Group.Trio
