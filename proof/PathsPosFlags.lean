import PathsPosSlices

/-!
# Retaining the physical flag after positional lifting

A position label may lose objects under old faces. Its remaining
vertices still lie in a common actual lifted simplex, so all the
geometric controls, including commutation of compressions and
the scalar action on the initial block, have one common witness.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples Assembly.Prism Assembly.Frame Spectrum
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K M A B : Type} [Ring A] [AddCommGroup M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R c : ℕ} {keep : I → Prop}
  {h : I → ℕ} {X : Matrix L h} {s : Levels I} {V : I → Space B} {n : ℕ}

lemma trail_empty {Y : Type} (f : Y → Y) (gs : List (Y → Y)) (c : Y) :
    Trail f gs c [] [c] := by
  induction gs generalizing f with
  | nil => exact .last _ _ _
  | cons g gs ih => exact .next _ (ih _)

lemma center_occurs {Y : Type} (P : Plan I Y) (i : I) :
    P.Occurs [i] [P.center i []] := .via (.drop _ _) .nil (trail_empty _ _ _)

lemma ordered_sublist {Y : Type} {P : Y → Y → Prop} {xs ys : List Y} (e : Ordered P ys)
    (h : xs.Sublist ys) : Ordered P xs :=
  ⟨fun _ a => e.same _ (h.subset a),e.pairs.sublist h⟩

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

def witness (X : Matrix L h) (s : Levels I) (V : I → Space B) (n : ℕ)
    (xs : List (Chart I B)) :=
  ∃ (p : Key I K) (ys : List (Chart I B)), E.Trace X p ∧ h p.1 ≤ n ∧
    (s.plan (lowers V) h n).Occurs (vertices p) ys ∧ xs.Sublist ys

lemma witness_root (X : Matrix L h) (s : Levels I) (V : I → Space B) (n : ℕ)
    {i : I} (e : h i = 0) :
    E.witness X s V n [base s V h n i] :=
  ⟨(i,[]),_,.start e,e.le.trans (Nat.zero_le _),center_occurs _ i,List.Sublist.refl _⟩

lemma witness_domain (f : Setup s X V keep) (n : ℕ) :
    Domain (s.stage ∘ Vertex.owner) (E.witness X s V n) (2*(s.width*n)) := by
  constructor
  · rintro xs ys b ⟨p,u,t,a,h,v⟩
    exact ⟨p,u,t,a,h,b.trans v⟩
  rintro xs ⟨p,u,t,a,h,v⟩ i hi j hj
  have g := Levels.mounted E f.fit n p t a _ (List.Sublist.refl _) _ h
  have m := t.nearby f.nearby a
  rw [two_mul]
  exact (m _ (g.inside i (v.subset hi))).symm.join (m _ (g.inside j (v.subset hj)))

lemma witness_geometry (f : Setup s X V keep) {xs : List (Chart I B)}
    (e : E.witness X s V n xs) :
    ∃ p, E.Trace X p ∧ h p.1 ≤ n ∧ p.2.length ≤ n ∧
      (∀ j ∈ xs, Near (s.width*n) (s.stage p.1) (s.stage j.owner)) ∧
      Ordered (EdgeData V (vertices p) (s.low n p.1) (s.high n p.1)) xs := by
  obtain ⟨p,u,t,a,e,x⟩ := e
  let _ := Levels.order h (lowers V)
  have k := Levels.mounted E f.fit n p t a _ (List.Sublist.refl _) _ e
  have b := evaluated (F:=s.flag (lowers V) h n) (V:=V) rfl (Levels.ready f.fit t a) e
  exact ⟨p,t,a,(E.length_le_wt p).trans (t.wt.le.trans a),
    fun j hj => t.nearby f.nearby a _ (k.inside _ (x.subset hj)),ordered_sublist b x⟩

lemma lift_allowed (f : Setup s X V keep) {u : ℕ → I →₀ M} {z : I →₀ M}
    (a : Filling s.stage (W.totalGrade h n) (W.run X) u z) (k : ℕ) :
    E.liftAt W X s V keep n u k ∈ held M
      (allowed (keep ∘ Vertex.owner) (E.witness X s V n)) := by
  intro q eq
  obtain ⟨r,t,p,_,tr,b,g,_⟩ := E.resolve_trace W f.visible (Levels.mounted E f.fit n)
    (a.degree (k+s.width*n)) q eq
  exact ⟨r,t,p,_,tr,b,g,List.Sublist.refl _⟩

lemma root_allowed (f : Setup s X V keep) (n : ℕ) {i : I} (e : h i=0) :
    allowed (keep ∘ Vertex.owner) (E.witness X s V n) (base s V h n i,([]:List (K × Chart I B))) :=
  ⟨by simp [Safe,vertices],f.visible.bottom i e,E.witness_root X s V n e⟩

end Alphabet
end HaefligerThurston.Paths
