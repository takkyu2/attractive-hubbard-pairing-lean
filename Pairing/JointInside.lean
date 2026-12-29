module

public import Pairing.TailRoom
public import Pairing.JointCutPrice
public import Pairing.OrderedBill

/-! # A simultaneous price for arbitrary finite families with room on each side of the cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel Spectral Filter Topology


variable {n m k l : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β θ : ℝ} {i : I} {Ω : Type} [Fintype Ω] {c : Cuts X n k}

def ends (I : Type) [Fintype I] (c : Cuts X n k) := nodes I c.w c.y
def starts (I : Type) [Fintype I] (c : Cuts X n k) := nodes I c.v c.x

omit [AddCommGroup X] in
theorem ends_inj {C : Fin n → Single X} (hc : c.holds C) :
    Function.Injective (ends I c) :=
  fun _ _ h => hc.down.injective ((tick_strict _).injective (congrArg Prod.fst h))

theorem cut_payment {C : Fin n → Single X} (hc : c.holds C)
    (W : Ω → Point X I n → Prop) (good : Ω → Record X n → Prop)
    (pay : Ω → Record X n → ℝ) {B : ℝ}
    (hm : ∀ T : Record X n, 0 ≤ Records.mass U β T)
    (hp : ∀ o T, 0 ≤ pay o T)
    (hs : ∀ o T, good o T → ∃ e : Equiv.Perm (Fin k), original δ t U μ β i T ≤
      pay o T * Panel.forced δ t U μ β i (ends I c) (starts I c ∘ e) (toggle (W o) T))
    (he : ∀ o T T', sameClock T T' → pay o T = pay o T')
    (hb : ∀ T, ∑ o, pay o T ≤ B) :
    Panel.amount δ t U μ β i good ≤ B * cutMass δ t U μ β i c :=
  clock_price W good pay hm hp (ends_inj hc) hs he hb

variable {w L : ℕ} {C : Fin m → Single X} {d : Cuts X m l}
  {ρ D r ε : ℝ} {g : Grid δ L} {p : Fin k → X → ℝ}
local notation "τ" => (Fin k → X)
local notation "P" => Supply.law p
local notation "n₀" => (fun n r => spanCount k m (long k m θ n - r) (short θ n) + r)

theorem inside_price (i : I) (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hc : d.holds C) (hb : Bound (ordered C) 1)
    (hU : 0 ≤ U) (hβ : 0 ≤ β) (hl : Supply.Estimate g w ρ t U μ β)
    (hD : 0 ≤ D) (hr : 0 < r) (he : 10^11*D*ρ ≤ r)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (h₁ : ∀ z, 2^Fintype.card I * (2*D*Supply.reach p z) ≤ r)
    (h₂ : ∀ z x, Swarm.Covers g w z x → Supply.reach p x ≤ D*Supply.reach p z)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type) [Fintype Ω] (a : ℕ), a ≤ long k m θ n →
      ∀ (B : ℝ) (F : τ → τ → ℝ) (good : τ → τ → Ω → Record X (n₀ n a) → Prop)
        (W : τ → τ → Ω → Point X I (n₀ n a) → Prop)
        (pay : τ → τ → Ω → Record X (n₀ n a) → ℝ),
      0 ≤ B → (∀ x y, F x y ≤ B * P x * P y) →
      (∀ x y o T, 0 ≤ pay x y o T) →
      (∀ x y o T, good x y o T → ∃ e : Equiv.Perm (Fin (k+l)),
        original δ t U μ β i T ≤ pay x y o T *
          Panel.forced δ t U μ β i (ends I (inset θ n a x d y)) (starts I (inset θ n a x d y) ∘ e)
            (toggle (W x y o) T)) →
      (∀ x y o T T', sameClock T T' → pay x y o T = pay x y o T') →
      (∀ x y T, ∑ o, pay x y o T ≤ F x y) →
      ∑ x, ∑ y, Panel.amount δ t U μ β i (good x y) ≤
        B * (Z δ t U μ β * (2*r^k) + ε) := by
  filter_upwards [joint_price i h hc hb hU hβ hl hD hr he hp hm h₁ h₂ hε,
    Records.mass_nonneg X hU hβ,eventually_ge_atTop (4*k+2*m)] with n hj h₀ hn
  intro Ω _ a ha B F good W pay hB hF hpay hs hclock hsum
  have hn' : n₀ n a = n := inset_time h hn ha
  have hpos : ∀ T : Record X (n₀ n a), 0 ≤ Records.mass U β T := by rw [hn']; exact h₀
  refine le_trans ?_ (hj B F hB hF)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← inset_price δ t U μ β i x y hc ha]
  exact cut_payment ((splice_ok _ _ x hc y).suffix a) (W x y) (good x y) (pay x y)
    hpos (hpay x y) (hs x y) (hclock x y) (hsum x y)

end AH.Sweep
