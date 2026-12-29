module

public import Pairing.TieTrace

/-! # When the input uniquely determines the regions and each corrected value -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

variable {u v c : E → ℤ} {x y' : E → Off}

def offsets (v u : E → ℤ) (e : E) : Off := (v e,u e)
def keep (F : Finset E) (u v : E → ℤ) (T : Finset E) (J : Finset I) :=
  K.permit G J T (offsets v u) ∧ K.frozen J T = F ∧ ∀ e, |v e| ≤ (G.m:ℤ)

def allowed (F : Finset E) (u : E → ℤ) :=
  ∃ v T J, K.keep G F u v T J

def picked (F : Finset E) (u : E → ℤ) : E → ℤ :=
  if h : K.allowed G F u then Classical.choose h else 0

def Determined :=
  ∀ F u v T J v' T' J', K.keep G F u v T J → K.keep G F u v' T' J' →
    v = v' ∧ T = T' ∧ J = J'

def start (F : Finset E) (c : E → ℤ) :=
  c ∈ base G.n ∧ ∀ e ∈ Fᶜ, c e ∈ centers (G.n e) G.m G.R

theorem kept (h : K.history G (t,T,J,x) ≠ 0) :
    K.keep G (K.frozen J T) (fun e => (x e).2) (fun e => (x e).1) T J := by
  obtain ⟨_,hp,hb⟩ := K.active G h
  refine ⟨hp,rfl,fun e => ?_⟩
  by_cases he : e ∈ K.frozen J T
  · simp [hp.2.2.1 e he]
  exact (hb e (mem_compl.mpr he)).2

theorem started (h : K.history G (t,T,J,x) ≠ 0) :
    start G (K.frozen J T) (fun e => t e - (x e).1) := by
  obtain ⟨ht,hp,hb⟩ := K.active G h
  refine ⟨(within G.n _).mpr (fun e => ?_),fun e he => (hb e he).1⟩
  by_cases he : e ∈ K.frozen J T
  · simpa [hp.2.2.1 e he] using (within G.n t).mp ht e
  exact (coeff_pos ..).mp (G.gap.at_center (hb e (mem_compl.mpr he)).1)

variable {G K}
omit [Fintype I] in
theorem chosen (ha : K.allowed G F u) :
    ∃ T J, K.keep G F u (K.picked G F u) T J := by
  rw [picked,dite_eq_left ha]
  exact Classical.choose_spec ha

omit [Fintype I] in
theorem Determined.output (hd : K.Determined G) (hv : K.keep G F u v T J) :
    K.picked G F u = v := by
  obtain ⟨T',J',he⟩ := chosen (show K.allowed G F u from ⟨v,T,J,hv⟩)
  exact (hd _ _ _ _ _ _ _ _ he hv).1

theorem Determined.one (hd : K.Determined G) :
    Set.InjOn K.record (support (K.history G)) := by
  rintro ⟨t,T,J,x⟩ hx ⟨t',T',J',x'⟩ hx' he
  simp only [record,Prod.mk.injEq] at he
  obtain ⟨hF,hc,hu⟩ := he
  have h₁ := K.kept G hx
  have h₂ := K.kept G hx'
  rw [← hF,← hu] at h₂
  obtain ⟨hv,rfl,rfl⟩ := hd _ _ _ _ _ _ _ _ h₁ h₂
  have he' : x = x' := funext fun e => Prod.ext (congrFun hv e) (congrFun hu e)
  subst x'
  have ht : t = t' := funext fun e => sub_left_inj.mp (congrFun hc e)
  rw [ht]

end Kit
end AH.Tie
