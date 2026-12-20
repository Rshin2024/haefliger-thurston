import FiniteSlotAlign

/-!
# From exact transport to inverse charts and back

The first calculation is the Euclidean analogue of the destination
identity on torus maps. Local inverse agreement suffices for a
trajectory remaining in the tested region.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Filter Topology
open AffinePlot (Point Param last bary)

variable {T S E : Type}

def travel (p : T → Equiv.Perm E) (s t : T) (x : E) := p s ((p t).symm x)

def Same (U : Set E) (f g : T → Equiv.Perm E) :=
  ∀ x ∈ U, ∀ s t, travel f s t x = travel g s t x

variable {U : Set E} {f g : T → Equiv.Perm E}

lemma inverse_travel (p : T → Equiv.Perm E) (s t : T) (x y : E) :
    travel p s t x = y ↔ (p t).symm x = (p s).symm y :=
  (p s).eq_symm_apply.symm

theorem Same.destination (h : Same U f g)
    (P : S → E → T) {u v : S → Equiv.Perm E}
    (a : ∀ t z, (u t).symm z = (f (P t z)).symm z)
    (b : ∀ t z, (v t).symm z = (g (P t z)).symm z) : Same U u v := by
  intro x hx s t
  let y := travel u s t x
  have c := (inverse_travel u s t x y).mp rfl
  rw [a t,a s] at c
  have d := (inverse_travel f (P s y) (P t x) x y).mpr c
  have k := (h x hx (P s y) (P t x)).symm.trans d
  symm
  apply (inverse_travel v s t x y).mpr
  rw [b t,b s]
  exact (inverse_travel g (P s y) (P t x) x y).mp k

variable [NormedAddCommGroup E]

lemma Same.align [TopologicalSpace T] (h : Same U f g) {x : E} (hx : U ∈ 𝓝 x) :
    Align f g x x := by
  intro t
  refine ⟨(f t)⁻¹ * g t,?_⟩
  have e : Tendsto (fun q : T × E => x+q.2) (𝓝 (t,0)) (𝓝 x) := by
    simpa only [Pi.add_apply,add_zero] using!
      (((continuous_const (y:=x)).add continuous_snd).continuousAt (x:=(t,(0:E)))).tendsto
  filter_upwards [e hx] with q hq
  change (f q.1).symm (x+q.2) = (f t).symm (travel g t q.1 (x+q.2))
  rw [← h _ hq t q.1,travel,Equiv.symm_apply_apply]

variable [NormedSpace ℝ E] {n : ℕ}

theorem trajectory {u v : Plot E n} (z d : E)
    (h : ∀ t, Align u.val v.val (u.val t z) (u.val t z+d)) (t : Point n) :
    v.val t (z+d) = u.val t z + d := by
  let f (s : Point n) := u.val s z
  let g (s : Point n) := (v.val s).symm (f s + d)
  have hf : Continuous f := u.valid.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨A,hA⟩ := h s s
    have ht : Tendsto (fun p : Point n => (p,f p - f s)) (𝓝 s) (𝓝 (s,0)) := by
      have e : Continuous (fun p : Point n => (p,f p-f s)) :=
        continuous_id.prodMk (hf.sub continuous_const)
      simpa only [sub_self] using (e.continuousAt (x:=s)).tendsto
    have he : ∀ᶠ p in 𝓝 s, z = A (g p) := by
      filter_upwards [ht.eventually hA] with p hp
      change (u.val p).symm (f s + (f p-f s)) =
        A ((v.val p).symm (f s + d + (f p-f s))) at hp
      rw [add_sub_cancel,show f s + d + (f p-f s) = f p + d by abel] at hp
      exact ((u.val p).symm_apply_apply z).symm.trans hp
    exact he.mono (fun _ hp => A.injective (hp.symm.trans he.self_of_nhds))
  have : PreconnectedSpace (Point n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
  have e := hg.apply_eq_of_preconnectedSpace t (last n)
  have e₀ : g (last n) = z+d := by simp [g,f,u.based,v.based];rfl
  exact (v.val t).eq_symm_apply.mp (e.trans e₀).symm

lemma trajectory_zero {u v : Plot E n} (z : E)
    (h : ∀ t, Align u.val v.val (u.val t z) (u.val t z)) (t : Point n) :
    v.val t z = u.val t z := by
  simpa using trajectory (u:=u) (v:=v) z 0 (by simpa using h) t

lemma fixed_of_align {u : Plot E n} {z : E} (h : Align u.val Plot.base.val z z)
    (t : Point n) : u.val t z = z :=
  trajectory_zero (u:=Plot.base) (v:=u) z (fun _ => h.symm) t

end HaefligerThurston.FiniteSlot
