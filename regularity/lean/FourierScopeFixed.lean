import FourierAgeRows
/-!
# A scale testing a subgroup with no numerical restrictions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Scope
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a b : G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
  {B : Subgroup G} {P : Wall.Price} {F : I → Prop}

def scale (B : Subgroup G) (P : Wall.Price) : Scale G where
  price := P
  near _ _ a b := a∈B ∧ b∈B
  unit _ := ⟨B.one_mem,B.one_mem⟩
  symm h := h.symm
  self h := ⟨h.1,h.1⟩
  weak h := h
  mono _ h := h
  inv h := ⟨B.inv_mem h.1,B.inv_mem h.2⟩
  mul x y := ⟨B.mul_mem x.1 y.1,B.mul_mem x.2 y.2⟩
  path e u g := by
    clear e
    induction g with
    | nil => exact u
    | next f _ ih =>
      have h := f.elim id And.symm
      exact ⟨h.1,(ih ⟨h.2,h.2⟩).2⟩

lemma good (P : Wall.Price) (k : ℕ) (f o : Bool) {L : Set G}
    (e : L ⊆ B) : (scale B P).Good k f o L :=
  ⟨fun _ x _ y => ⟨e x,e y⟩,fun _ _ x => ⟨e x,B.one_mem⟩⟩

def allowed (B : Subgroup G) (F : I → Prop) : AddSubgroup (Col I G) :=
  full (fun t => F t.1 ∧ ∀ a∈t.2.val, a∈B)

def Closed (B : Subgroup G) (F : I→Prop) (X : Matrix (shape G) h) :=
  ∀ i, F i → X.row i ∈ allowed B F

lemma batch_allowed {o : Bool}
    (u : (scale B P).batch S h τ k o n x) (e : ∀ i, S.ok k i → F i) :
    x ∈ allowed B F := by
  apply Terms.mem u
  rintro _ ⟨i,_,_,q,⟨L,g,w,hw,hv,rfl⟩,_,rfl⟩
  exact full_single (fun _ => ⟨e i q,fun a ha => (g.actor (hv _ ha)).1⟩)

def piece (x : Col I G) := ∃ i l, x = single i (simplex l)

theorem finite (x : Col I G) : ∃ m, Terms piece m x := by
  induction x using Finsupp.induction with
  | zero => exact ⟨_,Terms.zero⟩
  | single_add i a f nh nz ih =>
    clear nh nz
    obtain ⟨m,b⟩ := ih
    suffices d : ∃ n, Terms piece n (single i a) from
      d.elim fun _ g => ⟨_,g.add b⟩
    induction a using normal_induction with
    | zero => rw [single_zero];exact ⟨_,Terms.zero⟩
    | neg _ e =>
      obtain ⟨n,h⟩ := e
      rw [single_neg]
      exact ⟨_,h.neg⟩
    | add _ _ u v =>
      obtain ⟨_,x⟩ := u
      obtain ⟨_,y⟩ := v
      rw [single_add]
      exact ⟨_,x.add y⟩
    | init x l => exact ⟨_,Terms.single ⟨_,_,rfl⟩⟩

lemma pin_index {t : Pin I G} (e : t ∈ (pack x).support) : t.1 ∈ x.support := by
  have a : x ∈ full (fun p => p.1 ∈ x.support) := by
    change (AddMonoidHom.id _) x ∈ _
    apply column_mem
    intro i hi
    change single i (x i) ∈ _
    generalize x i = z
    induction z using normal_induction with
    | zero => simp
    | neg _ ih => rw [single_neg];exact AddSubgroup.neg_mem _ ih
    | add _ _ u v => rw [single_add];exact AddSubgroup.add_mem _ u v
    | init _ _ => exact full_single (fun _ => hi)
  exact full_mem a e

end HaefligerThurston.Fourier.Tower.Scope
