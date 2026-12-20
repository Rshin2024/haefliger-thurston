import Uniform.ForgetGerms

/-!
# The commuting square with the normal map

Barycentric weights remain unchanged when a string of germs is viewed at
a lower regularity. The resulting square commutes pointwise, so the path
in the linear realization can be retained exactly.
-/
noncomputable section
namespace RegularityProfile.Forget
open scoped Topology ContDiff

variable {R S T : Regularity} (h : R.val ≤ S.val) {n k : ℕ}

def cell (t : Δ k) (p : @GermNerve S n k) : @BGamma S n :=
  Quot.mk (Face (@germFace S n)) ⟨k,t,p⟩

def piece (z : Pieces (@GermNerve S n)) : @BGamma R n :=
  cell z.2.1 (nerve h z.2.2)

theorem piece_face (a b : Pieces (@GermNerve S n)) (e : Face (@germFace S n) a b) :
    piece h a = piece h b := by
  cases e with
  | glue i t p => exact Quot.sound (.glue i t (nerve h p) : Face (@germFace R n) _ _)

def realization (n : ℕ) : C(@BGamma S n,@BGamma R n) where
  toFun := Quot.lift (piece h) (piece_face h)
  continuous_toFun := continuous_quot_lift (piece_face h) (by
    apply continuous_sigma_iff.mpr
    intro k
    exact (continuous_quot_mk (r:=Face (@germFace R n))).comp
      ((continuous_sigmaMk («σ»:=fun j => Δ j × @GermNerve R n j) (i:=k)).comp
      (continuous_fst.prodMk ((nerve_continuous h n k).comp continuous_snd))))

theorem realization_cell (t : Δ k) (p : @GermNerve S n k) :
    realization h n (cell t p) = cell t (nerve h p) := rfl

theorem normal_square (z : @BGamma S n) :
    @normal R n (realization h n z) = @normal S n z := by
  induction z using Quot.ind with
  | mk p =>
    exact congrArg (fun a : LinearNerve n p.1 =>
      Quot.mk (Face (linearFace n)) ⟨p.1,p.2.1,a⟩) (nerve_derivative h p.2.2)

theorem realization_refl (z : @BGamma R n) :
    realization (R:=R) (S:=R) le_rfl n z = z := by
  induction z using Quot.ind with
  | mk p => exact congrArg (cell p.2.1) (nerve_refl p.2.2)

theorem realization_comp (g : S.val ≤ T.val) (z : @BGamma T n) :
    realization h n (realization g n z) = realization (R:=R) (S:=T) (h.trans g) n z := by
  induction z using Quot.ind with
  | mk p => exact congrArg (cell p.2.1) (nerve_comp h g p.2.2)

def framed (n : ℕ) : C(@Framed S n,@Framed R n) where
  toFun z := ⟨(realization h n z.val.1,z.val.2),
    z.property.1.trans (normal_square h _).symm,z.property.2⟩
  continuous_toFun :=
    (((realization h n).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _

theorem framed_basepoint (n : ℕ) :
    framed h n (@basepoint S n) = @basepoint R n := rfl

theorem framed_refl (x : @Framed R n) : framed (R:=R) (S:=R) le_rfl n x = x :=
  Subtype.ext (Prod.ext (realization_refl x.val.1) rfl)

theorem framed_comp (g : S.val ≤ T.val) (x : @Framed T n) :
    framed h n (framed g n x) = framed (R:=R) (S:=T) (h.trans g) n x :=
  Subtype.ext (Prod.ext (realization_comp h g x.val.1) rfl)

end RegularityProfile.Forget
