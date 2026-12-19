import PathsAuditPatch

/-!
# Equivalence of the simplex condition with local corner smoothness

After patching, all spatial slices in a neighborhood of a given
parameter are small perturbations of its actual diffeomorphism in
relative coordinates. This gives a common neighborhood consisting of
diffeomorphisms, with both directions jointly smooth there.
-/

noncomputable section
namespace HaefligerThurston.Paths.Audit
open Rapid AffinePlot Set Filter Topology
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {f : Point n → Diff E} {r : ℝ}
variable [FiniteDimensional ℝ E] {u : Param n × E → E}

def realized (u : Param n × E → E) :=
  {q : Param n | ∃ g : Diff E, ∀ x : E, g • x = u (q,x)}

lemma near_diffeomorphism (h : ContDiff ℝ ∞ u)
    (b : ∀ p x, r<‖x‖ → u (p,x)=x)
    (q : Param n) (g : Diff E) (v : ∀ x : E, u (q,x)=g • x) :
    realized u ∈ 𝓝 q := by
  let z := fun p : Param n => fun x : E => u (p,g⁻¹ • x)-x
  have hg : Inside g.val r := fun x hx => (v x).symm.trans (b q x hx)
  have hs : ContDiff ℝ ∞ (Function.uncurry z) :=
    (h.comp (contDiff_fst.prodMk ((smooth (g⁻¹)).comp contDiff_snd))).sub contDiff_snd
  have hk (p : Param n) (x : E) (a : r<‖x‖) : z p x=0 := by
    have e : g⁻¹ • x=x := hg.inv x a
    unfold z
    rw [e,b _ _ a,sub_self]
  have he : z q=0 := by
    funext x
    unfold z
    rw [v,smul_inv_smul,sub_self];rfl
  obtain ⟨W,o,a,_,d⟩ := small_neighborhood (u:=z) (r:=r) isOpen_univ
    (isCompact_singleton (x:=q)) (subset_univ _) (fun p _ => hk p)
    (fun _ _ => hs.contDiffAt) (by
      rintro _ rfl x
      rw [he,fderiv_zero,Pi.zero_apply,norm_zero]
      norm_num)
  apply mem_of_superset (o.mem_nhds (a rfl))
  intro p hp
  obtain ⟨k,_,y⟩ := single_shift
    (slice_smooth (u:=z) (p:=p) (fun _ => hs.contDiffAt)) (hk p) (d p hp)
  refine ⟨k*g,fun x => ?_⟩
  rw [mul_smul,y]
  unfold z
  rw [inv_smul_smul];abel

theorem extend (h : Corners f) : Admits f := by
  obtain ⟨u,r,s,e,b⟩ := patch h
  let U := interior (realized u)
  have c : domain n ⊆ U := fun p hp =>
    mem_interior_iff_mem_nhds.mpr (near_diffeomorphism s b p (f ⟨p,hp⟩) (e ⟨p,hp⟩))
  have a (q : Param n) : ∃ g : Diff E, q∈U → ∀ x : E, g • x = u (q,x) := by
    by_cases w : q∈U
    · obtain ⟨v,k⟩ := show q∈realized u from interior_subset w
      exact ⟨v,fun _ => k⟩
    exact ⟨1,fun d => False.elim (w d)⟩
  choose F y using a
  refine ⟨F,⟨r,U,isOpen_interior,c,?_,?_⟩,?_⟩
  · exact fun p hp x hx => (y p hp x).trans (b p x hx)
  · intro z hz
    apply (s.contDiffAt (x:=z)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (x:=z) (isOpen_interior.mem_nhds hz)]
      with w hw
    exact y w.1 hw w.2
  intro t
  exact FaithfulSMul.eq_of_smul_eq_smul (α:=E) (fun x => (y _ (c t.property) x).trans (e t x))

theorem corners_iff : Corners f ↔ Admits f := ⟨extend,corners⟩

end HaefligerThurston.Paths.Audit
