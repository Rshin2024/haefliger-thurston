import FourierEdgeCover
/-!
# Uniform fragment count and all-order control with a witness outside the exterior
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

abbrev Block (ι : Type) [Fintype ι] := Space ι × Pieces ι
def read (a : Block ι) := insert a.1 a.2

structure Local (ρ d : ℝ) (A : ℕ→ℝ) (E : Set (Graph.Ω ι)) (a : Block ι) : Prop where
  support : Rapid.Inside a.2.val.val ρ
  small : ∀ r, Rapid.gauge a.2.val r≤d*A r
  active : ∃ x : Space ι, ‖x‖<ρ ∧ project (a.1+x)∉E

lemma Local.weaken {a : Block ι} (h : Local ρ d A E a)
    (e : U⊆E) (hd : 0≤d) (v : A≤B) : Local ρ d B U a := by
  obtain ⟨x,hx,y⟩ := h.active
  exact ⟨h.support,fun r => (h.small _).trans (mul_le_mul_of_nonneg_left (v r) hd),
    x,hx,fun t => y (e t)⟩

lemma not_one {f : Pieces ι} (h : f≠1) : ∃ x, Rapid.act f.val x≠x :=
  by_contra fun e => h (Subtype.ext (Subtype.ext (Equiv.ext fun x =>
    by_contra fun a => e ⟨x,a⟩)))

lemma Fixed.union (a : Fixed E g) (b : Fixed V g) : Fixed (E∪V) g :=
  fun _ hx => hx.elim (fun e => a _ e) (fun v => b _ v)

variable [Nonempty ι] (hρ : 0<ρ) (hs : ρ≤1/8)
include hρ hs

theorem parts (L : List (Space ι)) (ha : NN A) :
    ∃ B, NN B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ E : Set (Graph.Ω ι),
      E ∪ reach L ρ = Set.univ → ∀ g : Lifts ι, Fixed E g → Bound d A g →
      ∃ v : List (Block ι), v.length ≤ L.length ∧ (v.map read).prod = g ∧
        ∀ p∈v, Local ρ d B E p := by
  induction L generalizing A with
  | nil =>
    refine ⟨A,ha,Eventually.of_forall fun _ E e g a _ => ⟨[],le_rfl,?_,by simp⟩⟩
    simp only [reach,List.not_mem_nil,Set.iUnion_of_empty,Set.iUnion_empty,
      Set.union_empty] at e
    subst E
    exact Subtype.ext (Equiv.ext (fun x => (a x trivial).symm))
  | cons p L ih =>
    let K := cut ι hρ A
    have hk : NN K := cut_nn _ _ ha
    let C := Graph.mulCost (fee K) A
    have hc : NN C := Graph.mul_nn (fee_nn hk) ha
    obtain ⟨B,hb,e⟩ := ih hc
    refine ⟨K⊔B,fun r => (hk r).trans (le_sup_left (a:=K r) (b:=B r)),?_⟩
    filter_upwards [positive,unit,e,paid (K 1) (by norm_num : (0:ℝ)<1/2)] with d hd hu u w
    intro E cover g ge a
    obtain ⟨f,hf,s,m⟩ := patch hρ p a hs w
    let g' := (insert p f)⁻¹*g
    have fixed : Fixed (E ∪ near p ρ) g' :=
      ((insert_preserves hf ge).inv.mul ge).union (remove hf hs)
    have b : Bound d K (insert p f) := fun r => (insert_gauge _ _ _).trans (m r)
    have v : Bound d C g' := (b.inv hk hd.le hu w).mul a ha hu
    rw [reach_cons,←Set.union_assoc] at cover
    obtain ⟨l,t,c,z⟩ := u _ cover g' fixed v
    have wz (x) (hx : x∈l) : Local ρ d (K⊔B) E x :=
      (z x hx).weaken Set.subset_union_left hd.le le_sup_right
    have eq : insert p f * (l.map read).prod=g := by rw [c];exact mul_inv_cancel_left _ _
    by_cases ef : f=1
    · rw [ef,map_one,one_mul] at eq
      exact ⟨l,t.trans (Nat.le_succ _),eq,wz⟩
    · obtain ⟨x,hx⟩ := not_one ef
      have l₁ := insert_zero hf hx
      have he : Local ρ d K E (p,f) :=
        ⟨s,m,x,l₁.1,fun y => l₁.2 (ge _ y)⟩
      refine ⟨(p,f)::l,Nat.succ_le_succ t,eq,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · exact he.weaken Set.Subset.rfl hd.le le_sup_left
      · exact wz _ u

theorem fragments (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) :
    ∃ J : ℕ, ∃ B, NN B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ E : Set (Graph.Ω ι),
      ∀ g : Lifts ι, Fixed E g → Bound d A g →
      ∃ v : List (Block ι), v.length≤J ∧ (v.map read).prod=g ∧
        ∀ p∈v, Local ρ d B E p := by
  obtain ⟨L,l⟩ := cover ι hρ
  obtain ⟨B,hb,e⟩ := parts hρ hs L ha
  exact ⟨L.length,B,hb,e.mono fun _ t E => t E (by rw [l,Set.union_univ])⟩


end HaefligerThurston.Fourier.Edge
