module

public import Pairing.LeapCost
public import Pairing.StraightVisit

/-! # Recover the full erasure curve just from endpoints and labelled leaps -/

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

def assigned {σ : Type} (v : ∀ i, Fin (m i+2) → σ) (f : ρ → σ) (θ : ρ → ι) :=
  ∀ a, ∃ j, f a = v (θ a) j

def jumpVector (e : J ↪ X) (z : Leap B J) := e z.arrival - e z.departure

def curve (e : J ↪ X) (I : Type) [Fintype I] (D : B → Bin n) (q : ρ → Leap B J)
    (w : Tickets D q) (θ : ρ → ι) (x : ι → X) (i : ι) (z : Stamp (side n) (Sweep.width X I)) :=
  x i + ∑ a, if θ a = i ∧ moment X I D q w a < z then jumpVector e (q a) else 0

variable (g : Scan e δ F c S D T K L h) (p : Paths (display e I F c S D T L) u m v)
  (r : JumpRoster e I F c S D T L (Paths.used v) q w f) (o : assigned v f θ)
  {i : ι} {j : Fin (m i+2)} {a : ρ} {z : Stamp (side n) (Sweep.width X I)}
local notation "P₀" => 𝒜 (v i j)
local notation "γ₁" => curve e I D q w θ x
include g p r o

omit g o p r [Fintype ρ] [Fintype B] [Fintype X] [Fintype I] [AddCommGroup X] in
theorem used_step {σ : Type} {v : ∀ i, Fin (m i+2) → σ} {s : σ} (h : s ∈ Paths.used v) :
    ∃ i, ∃ j, s = v i j := by
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  exact ⟨_,_,he.symm⟩

omit g o p [Fintype ρ] [Fintype B] in
theorem JumpRoster.assign : ∃ θ : ρ → ι, assigned v f θ := by
  have hh (a : ρ) : ∃ i, ∃ j, f a = v i j := by
    exact used_step (r.sub a)
  choose θ hθ using hh
  exact ⟨θ,hθ⟩

omit [Fintype ρ] in
theorem JumpRoster.when_iff :
    θ a = i ∧ (P₀).enters.1 ≤ χ₁ a ∧ χ₁ a < (P₀).leaves.1 ↔ f a = v i j := by
  obtain ⟨k,hk⟩ := o a
  obtain ⟨h₁,_,_,h₂⟩ := (r.fires a).jumps g
  change (𝒜 (f a)).enters.1 < χ₁ a at h₁
  change χ₁ a < (𝒜 (f a)).leaves.1 at h₂
  constructor
  · rintro ⟨rfl,hl,hr⟩
    rw [hk] at h₁ h₂
    rcases lt_trichotomy k j with h|rfl|h
    · exact ((h₂.trans_le (p.leave_le _ h)).not_ge hl).elim
    · exact hk
    exact ((hr.trans_le (p.leave_le _ h)).not_ge h₁.le).elim
  intro he
  rw [he] at h₁ h₂
  have hh := p.shared (g.tiled (t := 0) (U := 0) (μ := 0) (β := 0)) _ k _ j (hk.symm.trans he)
  exact ⟨hh.1,h₁.le,h₂⟩

theorem JumpRoster.on_step (hl : (P₀).enters.1 ≤ z) (hr : z ≤ (P₀).leaves.1) :
    γ₁ i z = γ₁ i (P₀).enters.1 +
      ∑ a, if f a = v i j ∧ χ₁ a < z then jumpVector e (q a) else 0 := by
  rw [curve,curve,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [← r.when_iff g p o (a := a) (i := i) (j := j)]
  by_cases ha : θ a = i
  · rcases lt_or_ge (χ₁ a) (P₀).enters.1 with hh|hh
    · simp [ha,hh,hh.trans_le hl,not_le_of_gt hh]
    rcases lt_or_ge (χ₁ a) z with hv|hv
    · simp [ha,hh,not_lt_of_ge hh,hv,hv.trans_le hr]
    simp [ha,not_lt_of_ge hv,not_lt_of_ge hh]
  simp [ha]

theorem JumpRoster.initial (i : ι) :
    γ₁ i (𝒜 (v i 0)).enters.1 = x i := by
  unfold curve
  rw [sum_eq_zero,add_zero]
  intro a _
  apply ite_eq_right
  rintro ⟨rfl,h⟩
  obtain ⟨k,hk⟩ := o a
  have hh : (𝒜 (f a)).enters.1 < χ₁ a := ((r.fires a).jumps g).1
  rw [hk] at hh
  exact h.not_ge (((p.rising _).monotone (Fin.zero_le k)).trans hh.le)

end AH.Census.Group
