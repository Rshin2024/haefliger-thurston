import FiniteDirect.TransportJets

/-!
# Based permutations of finite-order transport

Fixing one simplex parameter gives a jointly extendible family of
permutations with all spatial jets continuous through the given order.
The inverse family is obtained by interchanging the two parameters.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteTransport
open scoped ContDiff Topology
open Filter Set Equiv Metric
variable {n k : ℕ} {T : Data n k} {p : Δ k → Perm (E n)}

/-- The given family admits local joint extensions at closed-simplex points. -/
def Joint (p : Δ k → Perm (E n)) : Prop :=
  LocalJoint FiniteDirect.order (fun t => (p t : E n → E n))

theorem Joint.of_global (F : Parameters k × E n → E n)
    (hF : ContDiff ℝ FiniteDirect.order F)
    (he : ∀ (t : Δ k) x, F (t.val,x) = p t x) : Joint p :=
  fun _ _ => ⟨univ,univ_mem,F,hF.contDiffOn,fun t x _ => he t x⟩

theorem Joint.spatial (h : Joint p) (t : Δ k) :
    ContDiff ℝ FiniteDirect.order (p t : E n → E n) :=
  LocalJoint.regular h t

theorem Joint.jets (h : Joint p) :
    Critical.Component.Jets FiniteDirect.order (fun t => (p t : E n → E n)) :=
  LocalJoint.jets h

theorem Joint.family (h : Joint p)
    (hs : ∃ R : ℝ, ∀ t, Critical.Shift.Supported (closedBall (0:E n) R) (p t))
    (hb : ∀ t, ContDiff ℝ FiniteDirect.order ((p t).symm : E n → E n)) :
    Critical.Component.Family FiniteDirect.order p :=
  ⟨hs,h.jets,hb⟩

/-- The value over t relative to the value over s. -/
def ofFamily (p : Δ k → Perm (E n)) : Data n k :=
  fun s t x => p t ((p s).symm x)

omit [FiniteDirect.Regularity] in
@[simp] theorem ofFamily_apply (p : Δ k → Perm (E n)) (s t : Δ k) (x : E n) :
    ofFamily p s t x = p t ((p s).symm x) := rfl

def Valid.perm (h : Valid T) (a b : Δ k) : Perm (E n) where
  toFun := T a b
  invFun := T b a
  left_inv x := (h.composition a b a x).trans (h.identity a x)
  right_inv x := (h.composition b a b x).trans (h.identity b x)

@[simp] theorem Valid.perm_apply (h : Valid T) (a b : Δ k) (x : E n) :
    h.perm a b x = T a b x := rfl

@[simp] theorem Valid.perm_symm_apply (h : Valid T) (a b : Δ k) (x : E n) :
    (h.perm a b).symm x = T b a x := rfl

@[simp] theorem Valid.perm_self (h : Valid T) (a : Δ k) : h.perm a a = 1 :=
  Equiv.ext (h.identity a)

theorem Valid.recover (h : Valid T) (a : Δ k) : ofFamily (h.perm a) = T :=
  funext fun s => funext fun t => funext fun x => h.composition s a t x

theorem Valid.joint (h : Valid T) (a : Δ k) : Joint (h.perm a) := by
  intro t x
  obtain ⟨V,hV,G,hG,e⟩ := h.smooth a t x
  let F := fun z : Parameters k × E n => (a.val,z.1,z.2)
  have hF : ContDiff ℝ FiniteDirect.order F :=
    contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  refine ⟨F ⁻¹' V, hF.continuous.continuousAt.preimage_mem_nhds hV,
    G ∘ F,hG.comp hF.contDiffOn (fun _ hz => hz),?_⟩
  exact fun s y hy => e a s y hy

theorem Valid.backJoint (h : Valid T) (a : Δ k) : Joint (fun t => (h.perm a t).symm) := by
  intro t x
  obtain ⟨V,hV,G,hG,e⟩ := h.smooth t a x
  let F := fun z : Parameters k × E n => (z.1,a.val,z.2)
  have hF : ContDiff ℝ FiniteDirect.order F :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  refine ⟨F ⁻¹' V, hF.continuous.continuousAt.preimage_mem_nhds hV,
    G ∘ F,hG.comp hF.contDiffOn (fun _ hz => hz),?_⟩
  exact fun s y hy => e s a y hy

theorem Valid.jets (h : Valid T) (a : Δ k) :
    Critical.Component.Jets FiniteDirect.order (T a) :=
  (h.joint a).jets

theorem Valid.family (h : Valid T) (a : Δ k) :
    Critical.Component.Family FiniteDirect.order (h.perm a) := by
  obtain ⟨R,hR⟩ := h.support
  exact (h.joint a).family ⟨R, fun t x hx => hR a t x
    (by simpa only [mem_closedBall_zero_iff, not_le] using hx)⟩
    (fun t => (h.backJoint a).spatial t)

end FiniteTransport
