module

public import Pairing.CourseKin
import Mathlib.Tactic.Abel

/-! # Reconstruct site indices without paying for extra labels or permutations -/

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

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u : Stamp (side n) (Sweep.width X I)}
  {f : ρ → Deck e I F c S D T L} {θ : ρ → ι} {x : ι → X}
local notation "E₁" => Paths.used v

variable [Nonempty J]

abbrev replay (e : J ↪ X) (δ : I → X) (D : B → Bin n) (x : ι → X)
    (s : Scripts ι B I) (a : MarkSlot s) : Leap B J :=
  let i := crew s a
  let b := slotOf s a
  let y := beforeBin D δ (x i) (s i) b
  ⟨b,Function.invFun e y,Function.invFun e (y + direction δ (s i b))⟩

abbrev Windows (D : B → Bin n) (s : Scripts ι B I) :=
  ∀ a : MarkSlot s, Fin (D (slotOf s a)).len

abbrev Program (ι I : Type) (D : B → Bin n) := Σ s : Scripts ι B I, Windows D s

variable {s : Scripts ι B I} {a : ρ ≃ MarkSlot s}
local notation "Q₁" => replay e δ D x s

variable (g : Scan e δ F c S D T K L h) (p : Paths (display e I F c S D T L) u m v)
  (r : JumpRoster e I F c S D T L (Paths.used v) q w f) (o : assigned v f θ)
  {i : ι} {j : Fin (m i+2)} {z : Stamp (side n) (Sweep.width X I)}
include g p r o

variable (hx : ∀ i, (display e I F c S D T L (Paths.start v i)).enters.2 = x i)
  (d : Ribbon S D L) (hs : Spelling δ e q θ s a)
include hx d hs

theorem JumpRoster.replay_eq (b : ρ) : Q₁ (a b) = q b := by
  have ho : crew s (a b) = θ b := congrArg Prod.fst (hs.index b)
  have ht : slotOf s (a b) = (q b).bin := congrArg Prod.snd (hs.index b)
  have hu := (hs.departure (x := x) (w := w) d b).symm.trans (r.departure g p o hx b)
  have he (j : J) : Function.invFun e (e j) = j := Function.leftInverse_invFun e.injective j
  have hv : e (q b).departure + jumpVector e (q b) = e (q b).arrival := by unfold jumpVector; abel
  simp only [replay,ho,ht,hu,hs.delta,hv,he]

theorem JumpRoster.spells :
    Spelling δ e Q₁ (crew s) s (Equiv.refl _) := by
  refine ⟨fun _ => rfl,?_⟩
  intro y
  obtain ⟨b,rfl⟩ := a.surjective y
  have ho : crew s (a b) = θ b := congrArg Prod.fst (hs.index b)
  rw [ho,r.replay_eq g p o hx d hs]
  exact hs.delta b

theorem JumpRoster.permute :
    ∃ (w' : Tickets D Q₁) (f' : MarkSlot s → Deck e I F c S D T L),
      JumpRoster e I F c S D T L E₁ Q₁ w' f' ∧ assigned v f' (crew s) := by
  have hq : Q₁ = q ∘ a.symm := by
    funext y
    obtain ⟨b,rfl⟩ := a.surjective y
    rw [Function.comp_apply,Equiv.symm_apply_apply,r.replay_eq g p o hx d hs]
  have ho : crew s = θ ∘ a.symm := by
    funext y
    obtain ⟨b,rfl⟩ := a.surjective y
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrArg Prod.fst (hs.index b)
  rw [hq,ho]
  refine ⟨fun b => w (a.symm b),f ∘ a.symm,⟨r.inj.comp a.symm.injective,
    fun b => r.sub _,fun b => r.fires _,?_⟩,fun b => o _⟩
  intro j hj s' d' he
  obtain ⟨b,rfl⟩ := r.cover j hj _ _ he
  exact ⟨a b,by simp⟩

omit r o hs [Fintype ρ] in
theorem encode_paths :
    ∃ (s' : Scripts ι B I) (w' : Windows D s') (f' : MarkSlot s' → Deck e I F c S D T L),
      JumpRoster e I F c S D T L E₁ (replay e δ D x s') w' f' ∧ assigned v f' (crew s') ∧
      Spelling δ e (replay e δ D x s') (crew s') s' (Equiv.refl _) ∧
      ∀ i, afterAll δ (x i) (s' i) = (𝒜 (Paths.finish v i)).leaves.2 := by
  obtain ⟨ρ,_,q,w,f,hq⟩ := list_moves E₁
  obtain ⟨θ,ho⟩ := hq.assign
  obtain ⟨s',a',hs'⟩ := hq.words g (θ := θ)
  obtain ⟨w',f',h₁,h₂⟩ := hq.permute g p ho hx d hs'
  exact ⟨_,w',f',h₁,h₂,hq.spells g p ho hx d hs',fun i => hq.end_site g p ho hx i hs'⟩

end AH.Census.Group
