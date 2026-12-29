module

public import Pairing.PricingGate
public import Pairing.EditionSupply
public import Pairing.EditionLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Screening on cofinal meshes of arbitrarily prescribed divisibility -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}

variable {l₉ : ℕ}
local notation "e₀" => dilate t U

open Veil
variable {p : ℝ} {m j r : ℕ}
local notation "g₁" => Screening B M K H p q e₀
local notation "g₂" => (root e₀)

open Spectral
variable {X I C : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype C]
    {δ : I → X} {l n : ℕ} {i₀ : I} {μ : ℝ} {g : Grid δ (side l)}
    {ρ : C → C → ℕ} {F : Beacon.Label m X → C} {S : Finset (Beacon.Label m X)}
    {p₀ : Bool → Beacon.Label m X} {J : ℕ}
local notation "g₃" => Beacon.length (m := m) g

omit [Fintype X] [Fintype I] [Fintype C] [AddCommGroup X] in
theorem cofinal (m R : ℕ) :
    ∃ᶠ n in atTop, ∃ k j, side n = j+j ∧ side n = side m*k ∧ 0 < k ∧ R+1 ∣ k := by
  intro hn
  obtain ⟨n,hn⟩ := eventually_atTop.1 hn
  let a := (R+1)*(n+4)
  let v := side m*a
  have h₁ : n+4 ≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : a ≤ v := Nat.le_mul_of_pos_left _ (by unfold side; omega)
  have hv : side (v+v-4) = v+v := by unfold side; omega
  exact hn (v+v-4) (by omega)
    ⟨a+a,v,hv,by rw [hv,Nat.mul_add],by omega,dvd_add (dvd_mul_right ..) (dvd_mul_right ..)⟩

variable [NeZero J]

theorem Screening.sparse (a : g₁) (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β)
    (hm : (side m:ℝ) ≤ H*(β*scale t U)) (hρ : Veil.Measure ρ) (hg : Growth ρ B)
    (hF : ∀ x y, ρ (F x) (F y) ≤ g₃ x y)
    (hA : ∀ x, (S.filter fun i => F i = x).card ≤ M)
    (h₄ : 1 ≤ q^D * J) (p₀ : Bool → Beacon.Label m X) (i₀ : I) :
    ∀ᶠ n in atTop, ∀ (k j : ℕ), side n = j+j → side n = side m*k → 0 < k →
      ∃ hz : 0 < (Beacon.samples δ t U μ β i₀ (side n)).total,
        Rare (Veil.Gate.choose ((Beacon.samples δ t U μ β i₀ (side n)).law hz) J (Beacon.Bond m X)) ρ
          (Lens.impact ρ g₃ F S K D q (Beacon.readLevel δ t U μ β g₂ e₀ i₀ k
            (Veil.route g₃ p₀))) p := by
  have h := Beacon.rare_levels i₀ g hs hd ht hU hμ hβ a.floor a.within
    (a.hopping ht hU hd) (a.time ht hU hβ hm) (Veil.direct p₀ g₃) hρ hg hF hA
    a.pos.le a.small a.target.le a.price a.high h₄
  filter_upwards [Edition.mesh_limit.eventually h] with n hn k j hj he hk
  exact hn n k j rfl hj he hk

end AH.Census.Group.Pricing
