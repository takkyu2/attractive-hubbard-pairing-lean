module

public import Pairing.WordTotal
public import Pairing.TraceStep

/-! # Reading each departure site and the two endpoints on a path -/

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
local notation "γ₁" => curve e I D q w θ x
include g p r o

omit p o [Fintype ρ] in
theorem JumpRoster.words :
    ∃ (s : Scripts ι B I) (a : ρ ≃ MarkSlot s), Spelling δ e q θ s a := by
  have hh (a : ρ) : ∃ d : Dir I, AH.offset δ d = jumpVector e (q a) := by
    obtain ⟨⟨⟨y,i⟩,b⟩,ha,hb⟩ := (r.fires a).edge g
    refine ⟨(i,!b),?_⟩
    rw [jumpVector,ha,hb]
    cases b <;> simp [AH.offset,src,dst]
  choose d hd using hh
  obtain ⟨s,a,ha⟩ := mark_slots (p := fun a => (θ a,(q a).bin))
    (fun _ _ h => r.distinct g (congrArg Prod.snd h)) d
  exact ⟨s,a,fun b => (ha b).1,fun b => by rw [(ha b).2]; exact hd b⟩

variable (hx : ∀ i, (display e I F c S D T L (Paths.start v i)).enters.2 = x i)
include hx

theorem JumpRoster.reach (i : ι) (j : Fin (m i+2)) :
    γ₁ i (𝒜 (v i j)).enters.1 = (𝒜 (v i j)).enters.2 := by
  refine Fin.cases ((r.initial g p o (x := x) i).trans (hx i).symm) (fun b => ?_) j
  rw [← p.link]
  exact (r.follows_all g p o hx i b.castSucc).exit

theorem JumpRoster.departure (a : ρ) :
    γ₁ (θ a) (χ₁ a) = e (q a).departure := by
  obtain ⟨j,he⟩ := o a
  have h₁ : (𝒜 (f a)).enters.1 < χ₁ a := ((r.fires a).jumps g).1
  have h₂ : χ₁ a < (𝒜 (f a)).leaves.1 := ((r.fires a).jumps g).2.2.2
  have hs := (r.fires a).sites.1
  rw [he] at h₁ h₂ hs
  rw [r.on_step g p o h₁.le h₂.le,r.reach g p o hx,hs,sum_eq_zero,add_zero]
  intro b _
  apply ite_eq_right
  rintro ⟨hb,hh⟩
  exact hh.ne (congrArg (moment X I D q w) (r.inj (hb.trans he.symm)))

theorem JumpRoster.end_site (i : ι) {s : Scripts ι B I} {a : ρ ≃ MarkSlot s}
    (ha : Spelling δ e q θ s a) :
    afterAll δ (x i) (s i) = (𝒜 (Paths.finish v i)).leaves.2 := by
  rw [← ha.destination (w := w) (u := (𝒜 (Paths.finish v i)).leaves.1)]
  · exact (r.follows_all g p o hx i (Fin.last _)).exit
  rintro b rfl
  obtain ⟨j,he⟩ := o b
  have h₁ : χ₁ b < (𝒜 (f b)).leaves.1 := ((r.fires b).jumps g).2.2.2
  rw [he] at h₁
  rcases (Fin.le_last j).eq_or_lt with h|h
  · rw [h] at h₁; exact h₁
  exact h₁.trans_le ((p.leave_le _ h).trans (p.positive _ _).le)

end AH.Census.Group
