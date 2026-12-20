import FiniteDirect.Order
import FiniteDirect.LiftFrameCell

/-! The framed point of a finite weighted string. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.FramedString
open scoped Topology unitInterval
open Hur LiftFrame

variable {m n : ℕ} {X : Type} [TopologicalSpace X]

lemma normal_eq (s : FramedString n m) :
    normalSimplex (Model n) m s.str = ratios s.M := by
  apply Subtype.ext
  funext i j
  exact eq_mul_inv_iff_mul_eq.mpr (s.frame i j)

def point (s : FramedString n m) (t : S m) : Framed n :=
  ⟨((gamma (Model n)).cell t s.str,cone t s.M),
    (cone_zero t s.M).trans (congrArg ((bar (FiniteGerms.GL (Model n))).cell t) s.normal_eq.symm),
    cone_one t s.M⟩

lemma point_fst (s : FramedString n m) (t : S m) :
    (s.point t).val.1 = (gamma (Model n)).cell t s.str := rfl

lemma point_snd (s : FramedString n m) (t : S m) :
    (s.point t).val.2 = cone t s.M := rfl

def drop (s : FramedString n (m+1)) (i : Fin (m+2)) : FramedString n m where
  str := restrictΓ (Model n) i.succAbove s.str
  M := s.M ∘ i.succAbove
  frame _ _ := s.frame _ _

lemma point_face (s : FramedString n (m+1)) (i : Fin (m+2)) (t : S m) :
    s.point (Hur.insert i t) = (s.drop i).point t :=
  Subtype.ext (Prod.ext ((gamma (Model n)).cell_glue i t s.str) (cone_face s.M i t))

lemma continuous_point (s : X → FramedString n m) (t : X → S m)
    (h : Continuous (fun x => (s x).str)) (hm : ∀ i, Continuous (fun x => (s x).M i))
    (ht : Continuous t) : Continuous (fun x => (s x).point (t x)) := by
  apply Continuous.subtype_mk
  exact (((gamma (Model n)).cell_continuous _).comp (ht.prodMk h)).prodMk
    (cone_cont.comp (ht.prodMk (continuous_pi hm)))

lemma continuousOn_point (s : X → FramedString n m) (t : X → S m) {U : Set X}
    (h : ContinuousOn (fun x => (s x).str) U)
    (hm : ∀ i, ContinuousOn (fun x => (s x).M i) U)
    (ht : ContinuousOn t U) : ContinuousOn (fun x => (s x).point (t x)) U :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_point (fun x : U => s x.val) (fun x : U => t x.val)
      (continuousOn_iff_continuous_domRestrict.mp h)
      (fun i => continuousOn_iff_continuous_domRestrict.mp (hm i))
      (continuousOn_iff_continuous_domRestrict.mp ht)

/-- An inactive vertex can have arbitrary data. -/
lemma point_congr (s s' : FramedString n m) (t : S m)
    (v : ∀ i, t.val i ≠ 0 → s.str.val.1 i = s'.str.val.1 i)
    (g : ∀ i j, t.val i ≠ 0 → t.val j ≠ 0 → s.str.val.2 i j = s'.str.val.2 i j)
    (d : ∀ i, t.val i ≠ 0 → s.M i = s'.M i) : s.point t = s'.point t := by
  induction m with
  | zero =>
    have u (i : IX 0) : t.val i ≠ 0 := fun e => rim_empty t ⟨i,e⟩
    have h : s.str = s'.str := Subtype.ext (Prod.ext (funext fun i => v i (u i))
      (funext fun i => funext fun j => g i j (u i) (u j)))
    exact Subtype.ext (Prod.ext (congrArg ((gamma (Model n)).cell t) h)
      (congrArg (cone t) (funext fun i => d i (u i))))
  | succ m ih =>
    by_cases q : Rim t
    · obtain ⟨i,w,rfl⟩ := rim_insert q
      rw [point_face,point_face]
      apply ih
      · exact fun j hj => v _ (by rwa [insert_other])
      · exact fun j k hj hk => g _ _ (by rwa [insert_other]) (by rwa [insert_other])
      · exact fun j hj => d _ (by rwa [insert_other])
    have u (i : IX (m+1)) : t.val i ≠ 0 := fun e => q ⟨i,e⟩
    have h : s.str = s'.str := Subtype.ext (Prod.ext (funext fun i => v i (u i))
      (funext fun i => funext fun j => g i j (u i) (u j)))
    exact Subtype.ext (Prod.ext (congrArg ((gamma (Model n)).cell t) h)
      (congrArg (cone t) (funext fun i => d i (u i))))

end FiniteOrderTools.FiniteGerms.FramedString
