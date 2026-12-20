import FiniteDirect.Order
import FiniteDirect.LiftFramePath
import FiniteDirect.LiftFrameLift

/-!
# Putting compact families in canonical framed form

A compact metric family of paths from a map to the vertex in BGL can
be replaced, relative to both endpoints, by the cones of a continuous
family of homogeneous frames. Thus Framed n admits this replacement
over the unchanged map into the fat realization of the germ groupoid.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval
open ReadCut LiftFrame

variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X]

def Frame.rebase {p q : BGL n} (F : Frame p) (e : p = q) : Frame q where
  M := F.M
  agrees := by cases e; exact F.agrees

omit [FiniteDirect.Regularity] in
lemma Frame.rebase_cone {p q : BGL n} (F : Frame p) (e : p = q) :
    (F.rebase e).cone = F.cone := by cases e; rfl

omit [FiniteDirect.Regularity] in
theorem can_cone (b : C(X,BGL n)) (l : C(X,C(I,BGL n)))
    (h₀ : ∀ x, l x 0 = b x) (h₁ : ∀ x, l x 1 = vertex n) :
    ∃ F : ∀ x, Frame (b x),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (FiniteGerms.GL (Model n))) r (b x)},
      ∃ H : l.Homotopy ⟨fun x => (F x).cone,Frame.continuous_cone F b.continuous hM⟩,
        ∀ s x, H (s,x) 0 = b x ∧ H (s,x) 1 = vertex n := by
  let P := fun u : X × I => l u.1 u.2
  have hp : Continuous P := (l.continuous.comp continuous_fst).eval continuous_snd
  obtain ⟨F,hF,one⟩ := lift_paths hp h₁
  let D := fun x => (F (x,0)).rebase (h₀ x)
  have hD (r) : ContinuousOn (fun x => (D x).M r) {x | active r (b x)} := by
    refine (hF r).comp (continuous_id.prodMk (continuous_const (y := (0:I)))).continuousOn ?_
    intro x hx
    change active r (l x 0)
    rw [h₀]
    exact hx
  refine ⟨D,hD,?_⟩
  let S := fun p : X × I × I => (F (p.1,p.2.1)).cone p.2.2
  have hS : Continuous S :=
    ((Frame.continuous_cone F hp hF).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).eval
        (continuous_snd.comp continuous_snd)
  refine family_square _ _ h₀ h₁ (fun x => (D x).cone_zero)
    (fun x => (D x).cone_one) _ (unitLoop_null (FiniteGerms.GL (Model n))) S hS
    (fun x t => (F (x,t)).cone_zero) ?_ ?_ (fun x t => (F (x,t)).cone_one)
  · exact fun x t => ContinuousMap.congr_fun ((F (x,0)).rebase_cone (h₀ x)).symm t
  · exact fun x t => ContinuousMap.congr_fun
      (cone_terminal (F (x,1)) (h₁ x) (one (x,1) rfl)) t

/-- Canonical framing, with the base germ map fixed throughout the homotopy. -/
theorem can_frame_over (f : C(X,Framed n)) :
    ∃ F : ∀ x, Frame (normalBundle n (f x).val.1),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (FiniteGerms.GL (Model n))) r (normalBundle n (f x).val.1)},
      ∃ H : f.Homotopy ⟨fun x => (F x).point,
        Frame.continuous_point F f.continuous.subtype_val.fst hM⟩,
        ∀ (s : I) (x : X), (H (s,x)).val.1 = (f x).val.1 := by
  let b : C(X,BGL n) := ⟨fun x => normalBundle n (f x).val.1,
    (normalBundle n).continuous.comp f.continuous.subtype_val.fst⟩
  let l : C(X,C(I,BGL n)) := ⟨fun x => (f x).val.2,f.continuous.subtype_val.snd⟩
  obtain ⟨F,hM,H,hH⟩ := can_cone b l (fun x => (f x).property.1)
    (fun x => (f x).property.2)
  refine ⟨F,hM,{
    toFun := fun p => ⟨((f p.2).val.1,H p),hH p.1 p.2⟩
    continuous_toFun := ((f.continuous.subtype_val.fst.comp continuous_snd).prodMk
      H.continuous).subtype_mk _
    map_zero_left := fun x => Subtype.ext (Prod.ext rfl (H.apply_zero x))
    map_one_left := fun x => Subtype.ext (Prod.ext rfl (H.apply_one x)) },fun _ _ => rfl⟩

theorem can_frame (f : C(X,Framed n)) :
    ∃ F : ∀ x, Frame (normalBundle n (f x).val.1),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (FiniteGerms.GL (Model n))) r (normalBundle n (f x).val.1)},
        f.Homotopic ⟨fun x => (F x).point,
          Frame.continuous_point F f.continuous.subtype_val.fst hM⟩ := by
  obtain ⟨F,hM,H,_⟩ := can_frame_over f
  exact ⟨F,hM,⟨H⟩⟩

end FiniteOrderTools.FiniteGerms
