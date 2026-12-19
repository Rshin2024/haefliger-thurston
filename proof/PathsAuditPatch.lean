import AffinePlotOpen
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local smoothness at corners and a single joint extension

The local condition only asks for smooth extensions of the forward
evaluation, separately near each parameter and spatial point. All
support conditions on the input are imposed on the closed simplex.
-/

noncomputable section
namespace HaefligerThurston.Paths.Audit
open Rapid AffinePlot Set Filter Topology
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {f : Point n → Diff E} {r : ℝ}
open scoped Manifold

def Corners (f : Point n → Diff E) : Prop :=
  (∃ r, ∀ t, Inside (f t).val r) ∧
    ∀ (t : Point n) (x : E), ∃ U ∈ 𝓝 (t.val,x), ∃ u : Param n × E → E,
      ContDiffOn ℝ ∞ u U ∧
        ∀ (q : Point n) (y : E), (q.val,y)∈U → u (q.val,y)=f q • y

lemma corners (h : Admits f) : Corners f := by
  obtain ⟨F,⟨r,U,o,b,k,s⟩,e⟩ := h
  refine ⟨⟨r,fun t => by rw [← e t];exact k _ (b t.property)⟩,?_⟩
  intro t x
  refine ⟨U ×ˢ univ,(o.prod isOpen_univ).mem_nhds ⟨b t.property,trivial⟩,applyFamily F,?_,?_⟩
  · exact fun z v => (s z v.1).contDiffWithinAt
  intro q y _
  rw [applyFamily,e]

def constraint (f : Point n → Diff E) (r : ℝ) (z : Param n × E) : Set E :=
  if h : z.1∈domain n then {f ⟨z.1,h⟩ • z.2} else if r+1<‖z.2‖ then {z.2} else univ

lemma convex_constraint (f : Point n → Diff E) (r : ℝ) (z : Param n × E) :
    Convex ℝ (constraint f r z) := by
  unfold constraint
  split
  · exact convex_singleton _
  split
  · exact convex_singleton _
  exact convex_univ

lemma identity_constraint (h : ∀ t, Inside (f t).val r)
    (z : Param n × E) (a : r<‖z.2‖) :
    z.2 ∈ constraint f r z := by
  unfold constraint
  split
  · rename_i k
    exact (h ⟨z.1,k⟩ _ a).symm
  split
  · exact rfl
  exact mem_univ _

lemma outside_constraint (z : Param n × E) (a : z.1∉domain n) :
    z.2 ∈ constraint f r z := by
  rw [constraint,dite_eq_right a]
  split
  · exact rfl
  exact mem_univ _

lemma feasible (h : Corners f) (b : ∀ t, Inside (f t).val r) (z : Param n × E) :
    ∃ U ∈ 𝓝 z, ∃ u : Param n × E → E, ContDiffOn ℝ ∞ u U ∧
      ∀ y∈U, u y ∈ constraint f r y := by
  by_cases a : z.1∈domain n
  · by_cases v : r<‖z.2‖
    · have o : IsOpen {z : Param n × E | r<‖z.2‖} := isOpen_lt continuous_const continuous_snd.norm
      exact ⟨_,o.mem_nhds v,Prod.snd,contDiff_snd.contDiffOn,identity_constraint b⟩
    obtain ⟨U,u,g,s,e⟩ := h.2 ⟨z.1,a⟩ z.2
    let V := {y : Param n × E | ‖y.2‖ < r+1}
    have o : IsOpen V := isOpen_lt continuous_snd.norm continuous_const
    have t : z∈V := lt_add_of_le_of_pos (le_of_not_gt v) zero_lt_one
    refine ⟨U∩V,inter_mem u (o.mem_nhds t),g,s.mono inter_subset_left,?_⟩
    rintro y ⟨hu,hv⟩
    rw [constraint]
    split
    · rename_i q
      exact e ⟨y.1,q⟩ y.2 hu
    rw [ite_eq_right (not_lt.mpr (le_of_lt (show ‖y.2‖<r+1 from hv)))]
    exact mem_univ _
  have o : IsOpen {z : Param n × E | z.1∉domain n} :=
    (compact n).isClosed.isOpen_compl.preimage continuous_fst
  exact ⟨_,o.mem_nhds a,Prod.snd,contDiff_snd.contDiffOn,fun _ e => outside_constraint _ e⟩

variable [FiniteDimensional ℝ E]

theorem patch (h : Corners f) :
    ∃ (u : Param n × E → E) (r : ℝ), ContDiff ℝ ∞ u ∧
      (∀ (t : Point n) x, u (t.val,x)=f t • x) ∧
      ∀ p x, r<‖x‖ → u (p,x)=x := by
  obtain ⟨r,b⟩ := h.1
  obtain ⟨u,v⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (n:=⊤) 𝓘(ℝ, Param n × E) (convex_constraint f r) (fun z => by
      obtain ⟨U,k,g,s,e⟩ := feasible h b z
      exact ⟨U,k,g,s.contMDiffOn,e⟩)
  refine ⟨u,r+1,u.contMDiff.contDiff,?_,?_⟩
  · intro t x
    have a := v (t.val,x)
    rw [constraint,dite_eq_left t.property] at a
    exact a
  intro p x hx
  have a := v (p,x)
  rw [constraint] at a
  split at a
  · rename_i e
    exact (show u (p,x)=f ⟨p,e⟩ • x from a).trans
      (b _ _ ((lt_add_one r).trans hx))
  exact a

end HaefligerThurston.Paths.Audit
