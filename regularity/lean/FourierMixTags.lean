import FourierMixFlatten
/-!
# Passing signed output cells to the centered local test

A homogeneous zero term may have been written at an arbitrary degree.
The slice identity discards such terms without increasing the bound.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Finsupp hiding some

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {B : Labels h p} {x : I →₀ Normal (Actual ι)}

def tags (z : Profile) (D : ℕ) (B : Labels h p) : Scale.Tags I where
  ok i u := i ≤ D → B.ok (z.level i) u
  mono e a v := B.weaken (z.inc e) (a (e.trans v))

lemma replace {A : Type} [AddCommGroup A] {V W : A → Prop} {x : A}
    (a : Terms V m x) (e : ∀ y, V y → Terms W 1 y) : Terms W m x := by
  have y := a.map (AddMonoidHom.id _) e
  rw [mul_one] at y
  exact y

lemma slot {G : Type} [Group G] {R : Scale G} {T : Scale.Tags I} {u : I} {w : List G}
    (q : T.ok i u) (a : R.Good i true true {x | x ∈ w}) (l₀ : 0<w.length)
    (d : single u (simplex w) ∈ graded (shape G) h l) :
    Terms (R.centered T h i l) 1 (single u (simplex w)) := by
  have e := slicer_id d
  rw [slicer,diag_single,slice_simplex] at e
  split at e
  · exact Terms.single ⟨u,simplex w,w.length-1,q,
      ⟨_,a,w,by omega,fun _ hx => hx,rfl⟩,by omega,rfl⟩
  · rw [←e,single_zero];exact Terms.empty

namespace Guard
variable (v : Guard s U z P D)

lemma send {i : ℕ} (hi : i+1≤D) (a : z.level i ≤ k) (l₁ : k+2 ≤ z.level (i+1))
    (l₂ : 2^k*z.len i ≤ z.len (i+1)) (e : s.Live (k+1))
    (g : Terms (Cluster.items (poly M) (s.actualWords (torus ι) (raw s U (z.level i) (z.len i)))
      B k l) m x) :
    Terms (v.scale.centered (tags z D B) h (i+1) l) m x := by
  apply replace g
  intro y hy
  obtain ⟨d,u,w,hu,_,l₀,hw,hc,rfl⟩ := s.resolve (torus ι) _ e hy
  apply slot (u:=u) (w:=w) _ _ l₀ d
  · exact fun _ => B.weaken (by omega) hu
  have close (x) (hx : x∈w) (y) (hy : y∈w) :=
    return_pair a (z.one i) e l₁ l₂ (v.at_level hi) (hw _ hx) (hw _ hy) (hc _ hx _ hy)
  exact ⟨fun _ hx _ hy _ => (close _ hx _ hy).1,fun _ _ hx _ => (close _ hx _ hx).2⟩

lemma unrestricted {R : Set (Actual ι)} {t : Schedule ι H n} {T : Scale.Tags I}
    {B' : Labels h p} (hi : D < i) (ho : ∀ u, T.ok i u)
    (g : Terms (Cluster.items (poly M) (t.actualWords (torus ι) R) B' k l) m x) :
    Terms (v.scale.centered T h i l) m x := by
  apply replace g
  rintro _ ⟨⟨u,_,_,⟨S,j,_,_,w,hw,_,rfl⟩,rfl⟩,d⟩
  exact slot (ho _) ⟨fun _ _ _ _ => v.off hi,fun _ _ _ => v.off hi⟩ (by omega) d

end Guard
end HaefligerThurston.Fourier.Tower.Mix
