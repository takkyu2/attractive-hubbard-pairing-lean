module

public import Pairing.HiveLocal

/-! # Local observation at slots chosen after all regions have announced their seeds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : ι → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ θ γ : ℝ} {x y : ι → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {f : X → Word V I → Word W I → ℝ} {o : ι → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "Y" => dilate t U
local notation "𝒴" => Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b'
local notation "𝓑" => Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁
local notation "𝓕" => Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z'
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ f
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓛" => (fun (o : ι → X) (x : ι → X) (s : Scripts ι B I) => ∏ j, seeded w δ (x j) (o j) (f (o j)) (s j))

omit [Nonempty J] [Fintype J] [Fintype ι] in
theorem Ready.far_slots (h₀ : 𝓕 T) (s : 𝓑)
    (hv : Collection.slack a₁ a₂ (Fintype.card X) z₁ z₂)
    (x y : ι → X) (hx : ∀ j, x j ∈ Y₂) (hy : ∀ j, y j ∈ Y₂) :
    clearing e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y T := by
  have ha (j) : spare T a₁ (z₁ j) :=
    ⟨(hv.1 j).1,fun r hr hr' => h₀.free₁ _ hr.le ((Fin.le_def.mp hr').trans (hv.1 j).2)⟩
  have hb (j) : spare T a₂ (z₂ j) :=
    ⟨(hv.2 j).1,fun r hr hr' => h₀.free₂ _ hr.le ((Fin.le_def.mp hr').trans (hv.2 j).2)⟩
  have hh j := s.faces _ _ (hv.1 j).1 (hv.1 j).2 (hv.2 j).1 (hv.2 j).2 _ (hx j) _ (hy j)
  exact ⟨h₀.prepared,h₀.buffered,h₀.rim,h₀.pos,h₀.visible,h₀.early,h₀.late,h₀.distinct,ha,hb,
    fun j => (hh j).2.1,fun j => (hh j).1,fun j => (hh j).2.2⟩

omit [Fintype J] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] in
omit [Nonempty J] [Fintype X] [AddCommGroup X] in
theorem tested_nn {g : Scripts ι B I → ℝ} {good : Program ι I D → Record X (side n) → Prop}
    (hg : ∀ s, 0 ≤ g s) : 0 ≤ tested D g good T := by
  apply sum_nonneg
  intro j _
  unfold programScore
  split
  · exact hg _
  exact le_rfl

set_option maxHeartbeats 600000 in
theorem Survey.read_list (z : 𝒴) (s : 𝓑) (hm : MidClock w D z₀) (h₀ : 𝓕 T)
    (hv : Collection.slack a₁ a₂ (Fintype.card X) z₁ z₂)
    (hp : ∀ x m n, 0 ≤ f x m n) (o : ι ↪ X) (ho : ∀ j, o j ∈ Y₂) :
    (0 ≤ ∏ j, φ₀ (o j) T) ∧ (∏ j, φ₀ (o j) T) ≤ Collection.endpoints
      (fun x y => tested D (𝓛 o x) (𝓔 x y)) T := by
  have hP (x : ι → X) (u : Scripts ι B I) : 0 ≤ 𝓛 o x u :=
    prod_nonneg fun j _ => seeded_nn w _ _ (hp _) _
  have hU (x y : ι → X) : 0 ≤ tested D (𝓛 o x) (𝓔 x y) T := tested_nn (hP x)
  refine ⟨prod_nonneg fun j _ => ?_,?_⟩
  · unfold charges
    dsimp only
    split
    · exact hp ..
    exact le_rfl
  by_cases hφ : ∀ j, φ₀ (o j) T ≠ 0
  · have hc (j) := charged w (hφ j)
    obtain ⟨x,y,b,hb,hx⟩ := z.extract w hm (h₀.far_slots s hv) s.inner h₀.empty s.left s.right ho hc
    unfold Collection.endpoints
    apply le_trans _ (single_le_sum (fun x _ => sum_nonneg fun y _ => hU x y) (mem_univ x))
    apply le_trans _ (single_le_sum (fun y _ => hU x y) (mem_univ y))
    have hn (j) : 0 ≤ programScore D (𝓛 o x) (𝓔 x y) j T := by
      unfold programScore
      split
      · exact hP _ _
      exact le_rfl
    apply le_trans _ (single_le_sum (fun j _ => hn j) (mem_univ b))
    rw [programScore,ite_eq_left hb]
    apply le_of_eq
    refine prod_congr rfl fun j _ => ?_
    simp only [charges,ite_eq_left (hc j),(hx j).1,seeded,ite_eq_left (hx j).2]
  obtain ⟨j,hj⟩ := not_forall.mp hφ
  rw [prod_eq_zero (mem_univ j) (not_not.mp hj)]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => hU x y

end AH.Census.Group
