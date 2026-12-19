import BridgeFine
/-!
# Charges of individual surviving vertices in a change of basis

The relation is directed from the source label to the target. New
motions may be charged only while the scale is still active. Product
and horizontal composition keep the order of multiplication of Wall
coefficients, so this relation need not be symmetric or commutative.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor

structure Rule {G : Type} [Group G] (R : Scale G) (I : Type) (D : ℕ) where
  ok : ℕ → I → I → G → Prop
  mono : ∀ {k l s t a}, k≤l → ok k s t a → ok l s t a
  compose : ∀ {k s t u a b}, ok k s t a → ok k t u b → ok (k+1) s u (b*a)
  fresh : ∀ {k a}, k≤D → R.near k false a 1 → ∀ i, ok k i i a

variable {G I J : Type} [Group G] {R : Scale G} {D k l n m p r : ℕ}
  {s t : I} {i j : J} {h : J → ℕ} {q : J → I}
  {x y : Normal G} {w : Col J G} {a : G} {U V : Set G}

namespace Rule
variable (B : Rule R I D)

def allowed (q : J → I) (s : I) (k : ℕ) : AddSubgroup (Col J G) :=
  full (fun t => ∀ a∈t.2.val, B.ok k s (q t.1) a)

def Rows (q : J → I) (S : Tags J) (h : J → ℕ) (g : J → Col J G) (p v : ℕ) :=
  ∀ k i, h i≤p → S.ok k i → k+v≤D → g i ∈ B.allowed q (q i) (k+v)

lemma weaken (e : k≤l) : B.allowed q s k ≤ B.allowed q s l :=
  fun _ h _ ht a ha => B.mono e (full_mem h ht a ha)

lemma here (e : ∀ a∈U, B.ok k s (q i) a) (u : atom U n x) :
    single i x ∈ B.allowed q s k := by
  obtain ⟨v,_,h,rfl⟩ := u
  exact full_single (fun _ a ha => e _ (h a ha))

lemma face (e : ∀ a∈U, B.ok k s (q i) a) (u : atom U n x) :
    single i (Tuples.d G x) ∈ B.allowed q s k := by
  cases n with
  | zero =>
    obtain ⟨_,l,_,rfl⟩ := u
    rw [d_bottom (simplex_grade l),single_zero]
    exact AddSubgroup.zero_mem _
  | succ n =>
    exact ((d_limited u).change (singleAddHom i) (Q:=fun z => z ∈ B.allowed q s k)
      (fun _ w => B.here e w)).mem _ (fun _ t => t)

lemma product (e : ∀ a∈U, B.ok k s t a) (u : atom U n x)
    (f : ∀ b∈V, B.ok k t (q i) b) (v : atom V m y) :
    single i (y*x) ∈ B.allowed q s (k+1) := by
  obtain ⟨xs,a,b,rfl⟩ := u
  obtain ⟨ys,c,d,rfl⟩ := v
  let F := fun x : G × G => x.1*x.2
  let S := F '' (V ×ˢ U)
  have h : ∀ x∈S, B.ok (k+1) s (q i) x := by
    rintro _ ⟨x,hx,rfl⟩
    exact B.compose (e _ hx.2) (f _ hx.1)
  have g := induced_limited (T:=S) (f:=F) (fun p t => ⟨p,t,rfl⟩)
    (pair_count ys xs m n c a d b)
  exact (g.change (singleAddHom i) (Q:=fun z => z ∈ B.allowed q s (k+1))
    (fun _ w => B.here h w)).mem _ (fun _ t => t)

lemma act (e : ∀ a∈U, B.ok k s t a) (u : atom U n x) (v : w ∈ B.allowed q t k) :
    Wall.act x w ∈ B.allowed q s (k+1) := by
  apply pin_mem
  intro j hj
  rw [atomOf,act_single]
  have hw := List.length_pos_iff.mpr j.2.property.1
  exact B.product e u (V:={y | y ∈ j.2.val}) (fun y hy => full_mem v hj y hy)
    (m:=j.2.val.length-1) ⟨_,by omega,fun _ h => h,rfl⟩

end Rule
end HaefligerThurston.Fourier.Tower.Age
