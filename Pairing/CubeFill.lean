module

public import Pairing.CubeJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Routes in a variable environment with observed sites obscured on both sheets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

variable [Fintype I] {K : ℕ} {Z₀ : Ω → Finset I} {W₀ : Ω → Finset E}
  {c₁ c₂ : ℝ}

def fill (M : Map n u v a b) (loc : I → Cell n) (cost : I → ℕ) (Z : Finset I) :
    Map n u v a b := { M with holes := holes M.loc Z loc cost }

omit [Fintype E] [Fintype I] in
theorem Slope.fill (h : Slope M) (loc : I → Cell n) (cost : I → ℕ) (Z : Finset I) :
    Slope (Cubic.fill M loc cost Z) := ⟨h.inj,h.lip⟩

def safeEdges (u v : E → Cell n) (loc : I → Cell n) (cost : I → ℕ) (Z : Finset I)
    (A : Finset E) :=
  ∀ e, e ∉ A → ∃ i ∈ Z, gap (u e) (loc i) ≤ 3*cost i ∨ gap (v e) (loc i) ≤ 3*cost i

omit [Fintype E] [Fintype I] in
theorem cover (h : safeEdges u v loc cost Z W) (hl : Lower M.loc) :
    Route.covers (fill M loc cost Z) W := by
  intro e hu hv
  by_contra hn
  obtain ⟨i,hi,he|he⟩ := h _ hn
  · rw [(fill M loc cost Z).start] at he
    exact hu (mem_biUnion.mpr ⟨i,hi,covered hl he⟩)
  rw [(fill M loc cost Z).finish] at he
  exact hv (mem_biUnion.mpr ⟨i,hi,covered hl he⟩)

theorem sparse_cost (hs : Labels loc cost K) (hu : degree u d) (hm : Slope M) (hl : Slope L)
    (hc : 0 ≤ c₁) (hd : 0 ≤ c₂) (hq : 0 < q) (h₁ : q ≤ 1)
    (hz : Grants μ Z₀ (c₁^2) (outsidePrice K (q^2) cost))
    (hw : Grants μ W₀ (c₂^2) (insidePrice d (q^2))) (hδ : 0 ≤ δ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hp : choices*(stake d δ*(2*q)) ≤ ε/4) :
    μ (fun o => collision (fill M loc cost (Z₀ o)) (fill L loc cost (Z₀ o)) δ (W₀ o)) ≤
      c₁*c₂ * Real.exp ((2*ε+3*δ*d)*closeSum (projected M) (projected L)) := by
  have h := guard_sparse hs hu (F := M.loc) (G := L.loc) hm.lip hl.lip hc hd hq h₁ hz hw a b
  exact h.collision_le (mul_nonneg hc hd) (by positivity) he he' hp hu hδ
    (fun o => hm.fill loc cost (Z₀ o)) (fun o => hl.fill loc cost (Z₀ o))
    (fun o => screen (hm.fill loc cost (Z₀ o)) (hl.fill loc cost (Z₀ o))
      (Z := Z₀ o) (loc := loc) (cost := cost) rfl rfl (W₀ o))
    (fun _ => rfl) (fun _ => rfl)

theorem sparse_accept (hs : Labels loc cost K) (hu : degree u d) (hm : Slope M)
    (hc : 0 ≤ c₁) (hd : 0 ≤ c₂) (hq : 0 < q) (h₁ : q ≤ 1)
    (hz : Grants μ Z₀ (c₁^2) (outsidePrice K (q^2) cost))
    (hw : Grants μ W₀ (c₂^2) (insidePrice d (q^2))) (hp : growth*(2*q) ≤ 1/2) :
    1-4*(c₁*c₂)*(growth*(2*q)) ≤
      μ (fun o => bit ((fill M loc cost (Z₀ o)).ok (W₀ o))) := by
  let U := fun o => guard M.loc M.loc a b (Z₀ o) loc cost u (W₀ o)
  have h : Sparse μ U (c₁*c₂) (2*q) := guard_sparse hs hu hm.lip hm.lip hc hd hq h₁ hz hw a b
  have hh (x) := h.alert_le (mul_nonneg hc hd) (by positivity) hp x
  have ht (o) : 1 - (bit (alert (U o) a) + bit (alert (U o) b)) ≤
      bit ((fill M loc cost (Z₀ o)).ok (W₀ o)) := by
    by_cases ha : alert (U o) a
    · rw [bit_true ha]
      exact le_trans (by linarith [bit_nn (alert (U o) b)]) (bit_nn _)
    by_cases hb : alert (U o) b
    · rw [bit_true hb]
      exact le_trans (by linarith [bit_nn (alert (U o) a)]) (bit_nn _)
    have h₀ : Contains (fill M loc cost (Z₀ o)) (W₀ o) (U o) :=
      contains (hm.fill loc cost (Z₀ o)) (Z := Z₀ o) (loc := loc) (cost := cost) rfl _ _
    rw [bit_true (h₀.ok (hm.fill ..) ha hb),bit_false ha,bit_false hb]
    norm_num
  apply le_trans _ (μ.mono ht)
  rw [μ.sub,μ.const,μ.add]
  linarith [hh a,hh b]

end AH.Cubic
