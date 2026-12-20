import Uniform.Question

/-!
# Lowering regularity on étale arrows and their nerves

Only the forward and inverse regularity certificates change. The same
partial homeomorphism represents each arrow on its entire source.
-/
noncomputable section
namespace RegularityProfile.Forget
open scoped Topology ContDiff

variable {R S T : Regularity} (h : R.val ≤ S.val) {n k : ℕ}

def chart (f : @Chart S n) : @Chart R n :=
  ⟨f.val,f.property.1.of_le (WithTop.coe_le_coe.mpr h),
    f.property.2.of_le (WithTop.coe_le_coe.mpr h)⟩

def arrow : @Arrow S n → @Arrow R n :=
  Quot.lift (fun a : @Sample S n => @germ R n (chart h a.1) a.2.val a.2.property)
    (fun _ _ e => Quot.sound (show @same R n _ _ from e))

theorem arrow_continuous (n : ℕ) : Continuous (arrow (n:=n) h) := by
  rw [(isQuotientMap_quot_mk (r:=@same S n)).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro f
  exact (continuous_quot_mk (r:=@same R n)).comp
    (continuous_sigmaMk («σ»:=fun g : @Chart R n => ↥g.val.source) (i:=chart h f))

theorem arrow_germ (f : @Chart S n) (x : E n) (hx : x ∈ f.val.source) :
    arrow h (@germ S n f x hx) = @germ R n (chart h f) x hx := rfl

theorem arrow_source (a : @Arrow S n) : @source R n (arrow h a) = @source S n a := by
  induction a using Quot.ind
  rfl

theorem arrow_target (a : @Arrow S n) : @target R n (arrow h a) = @target S n a := by
  induction a using Quot.ind
  rfl

theorem arrow_derivative (a : @Arrow S n) :
    @derivative R n (arrow h a) = @derivative S n a := by
  induction a using Quot.ind
  rfl

theorem arrow_id (x : E n) : arrow h (@identity S n x) = @identity R n x := rfl

theorem composite {a b c : @Arrow S n} (e : @Composite S n a b c) :
    @Composite R n (arrow h a) (arrow h b) (arrow h c) := by
  obtain ⟨f,g,x,hx,hy,rfl,rfl,rfl⟩ := e
  exact ⟨chart h f,chart h g,x,hx,hy,rfl,rfl,rfl⟩

def nerve (p : @GermNerve S n k) : @GermNerve R n k :=
  ⟨(p.val.1,fun i j => arrow h (p.val.2 i j)),
    fun i j => ⟨(arrow_source h _).trans (p.property.1 i j).1,
      (arrow_target h _).trans (p.property.1 i j).2⟩,
    fun i => (congrArg (arrow h) (p.property.2.1 i)).trans (arrow_id h _),
    fun i j l => composite h (p.property.2.2 i j l)⟩

theorem nerve_continuous (n k : ℕ) : Continuous (nerve (n:=n) (k:=k) h) := by
  refine (continuous_subtype_val.fst.prodMk ?_).subtype_mk _
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (arrow_continuous h n).comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val.snd))

theorem nerve_face (i : V (k+1)) (p : @GermNerve S n (k+1)) :
    nerve h (@germFace S n k i p) = @germFace R n k i (nerve h p) := rfl

theorem nerve_derivative (p : @GermNerve S n k) :
    @differentiate R n k (nerve h p) = @differentiate S n k p :=
  Subtype.ext (funext fun i => funext fun j => arrow_derivative h (p.val.2 i j))

theorem arrow_refl (a : @Arrow R n) : arrow (R:=R) (S:=R) le_rfl a = a := by
  induction a using Quot.ind
  rfl

theorem arrow_comp (g : S.val ≤ T.val) (a : @Arrow T n) :
    arrow h (arrow g a) = arrow (R:=R) (S:=T) (h.trans g) a := by
  induction a using Quot.ind
  rfl

theorem nerve_refl (p : @GermNerve R n k) : nerve (R:=R) (S:=R) le_rfl p = p :=
  Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => arrow_refl (p.val.2 i j)))

theorem nerve_comp (g : S.val ≤ T.val) (p : @GermNerve T n k) :
    nerve h (nerve g p) = nerve (R:=R) (S:=T) (h.trans g) p :=
  Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => arrow_comp h g (p.val.2 i j)))

end RegularityProfile.Forget
