module

public import Pairing.Trajectory
import Mathlib.Tactic.Abel

/-! # Follows for every step of the trajectory, including its two quiet ends -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L

variable {T' : Record X (side n)}

variable {ρ : Type} [Fintype ρ] {q : ρ → Leap B J} {w : Tickets D q}
local notation "χ₁" => moment X I D q w

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u : Stamp (side n) (Sweep.width X I)}
  {f : ρ → Deck e I F c S D T L} {θ : ρ → ι} {x : ι → X}

variable (g : Scan e δ F c S D T K L h) (p : Paths (display e I F c S D T L) u m v)
  (r : JumpRoster e I F c S D T L (Paths.used v) q w f) (o : assigned v f θ)
  {i : ι} {j : Fin (m i+2)} {a : ρ} {z : Stamp (side n) (Sweep.width X I)}
local notation "P₀" => 𝒜 (v i j)
local notation "γ₁" => curve e I D q w θ x
include g p r o

theorem JumpRoster.follows_one (hx : γ₁ i (P₀).enters.1 = (P₀).enters.2) :
    follows (γ₁ i) P₀ := by
  have hh {z} (hl : (P₀).enters.1 < z) (hr : z ≤ (P₀).leaves.1) :=
    (r.on_step g p o (x := x) hl.le hr).trans (congrArg (· + _) hx)
  cases he : 𝒜 (v i j) with
  | quiet s b =>
    intro z hl hr
    have hw := hh (z := z) (by rw [he]; exact hl) (by rw [he]; exact hr)
    rw [sum_eq_zero,add_zero,he] at hw
    · exact hw
    intro a _
    apply ite_eq_right
    rintro ⟨h,_⟩
    obtain ⟨_,_,hm,_⟩ := (r.fires a).tags
    rw [h,he] at hm
    contradiction
  | move s d =>
    obtain ⟨a,ha⟩ := r.cover _ (Paths.uses i j) s d he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (r.fires a).jumps g
    obtain ⟨hx',hy'⟩ := (r.fires a).sites
    rw [ha,he] at h₁ h₂ h₃ h₄ hx' hy'
    refine ⟨χ₁ a,h₃,h₄,h₁,h₂,?_⟩
    intro z hl hr
    have hw := hh (z := z) (by rw [he]; exact hl) (by rw [he]; exact hr)
    rw [sum_eq_single a,he] at hw
    · change d.site = e (q a).departure at hx'
      change s.site = e (q a).arrival at hy'
      rw [hw]
      change d.site + (if f a = v i j ∧ χ₁ a < z then _ else _) = _
      simp only [ha,true_and,jumpVector,← hx',← hy']
      rcases le_or_gt z (χ₁ a) with h|h
      · simp [h,not_lt_of_ge h]
      rw [ite_eq_right (not_le_of_gt h),ite_eq_left h]
      abel
    · intro b _ hb
      apply ite_eq_right
      exact fun h => hb (r.inj (h.1.trans ha.symm))
    simp

theorem JumpRoster.follows_all (hx : ∀ i, (𝒜 (Paths.start v i)).enters.2 = x i) :
    ∀ i j, follows (γ₁ i) (𝒜 (v i j)) := by
  intro i j
  induction j using Fin.induction with
  | zero =>
    exact r.follows_one g p o ((r.initial g p o (x := x) i).trans (hx i).symm)
  | succ a ih =>
    apply r.follows_one g p o
    rw [← p.link i a]
    exact ih.exit

end AH.Census.Group
