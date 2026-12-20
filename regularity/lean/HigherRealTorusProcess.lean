import HigherRealTorusCorrection

/-! Finite preliminary correction in every positive vertical degree of
an arbitrary old Wall matrix. All row bounds are imposed only on the
specified set of active basis indices. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U : ℕ → Set G} {V : Set G} {R : ℕ → Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

/-- The data needed per old degree. The parameter k bounds the three
operator counts for every pass, and M bounds each old differential row. -/
def Process (X : Matrix (shape G) h) (S : Set I) (p M k : ℕ) (U : ℕ → Set G)
    (R : ℕ → Set (G × G)) (V : Set G) :=
  ∀ s n : ℕ, s + (n+1) = p →
    ∃ P : Pass X S p s n M k (U (s+1)) (U s) (R (s+1)) (R s), P.mid ⊆ V

def bill (p M k l s : ℕ) := l * (2 * ratio p M k + 1)^s

lemma bill_step (p M k l s : ℕ) :
    l * ratio p M k + bill p M k (l * ratio p M k) s ≤ bill p M k l (s+1) := by
  have he : 1 ≤ (2 * ratio p M k + 1)^s := Nat.one_le_pow _ _ (by omega)
  unfold bill
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (l * ratio p M k) he]


lemma lower_empty (z : Terms (Lower h S p 0 V) l x) : x = 0 := by
  apply terms_zero z (f:=AddMonoidHom.id _)
  rintro _ ⟨_,_,e,_⟩
  omega

namespace Process
variable (P : Process X S p M k U R V)
include P

theorem iterate (hs : s ≤ p) (a : Terms (Lower h S p s (U s)) l x)
    (c : Terms (Upper h S p s (R s)) l y) (e : classes (X.d (x+y)) = 0) :
    ∃ w z : Col I G,
      Terms (Lower h S (p+1) p V) (bill p M k l s) w ∧
      Terms (Upper h S p 0 (R 0)) (bill p M k l s) z ∧
      classes ((x+y) - X.d w) = classes z ∧ classes (X.d z) = 0 := by
  induction s generalizing x y l with
  | zero =>
    rw [lower_empty a,zero_add] at e ⊢
    exact ⟨0,y,.empty,by simpa [bill] using c,by simp,e⟩
  | succ s ih =>
    obtain ⟨Q,hQ⟩ := P s (p-(s+1)) (by omega)
    obtain ⟨v,u,t,hv,hu,ht,he,cy⟩ := Q.correction a c e hQ
    obtain ⟨w,z,hw,hz,ew,cz⟩ := ih (by omega) hu ht cy
    have he' := bill_step p M k l s
    refine ⟨v+w,z,(hv.add hw).enlarge he',hz.enlarge ((Nat.le_add_left _ _).trans he'),?_,cz⟩
    rw [map_add,← sub_sub,map_sub,he,← map_sub,ew]

theorem correct (a : Terms (Lower h S p p (U p)) l x) (e : classes (X.d x) = 0) :
    ∃ w z : Col I G,
      Terms (Lower h S (p+1) p V) (bill p M k l p) w ∧
      Terms (Upper h S p 0 (R 0)) (bill p M k l p) z ∧
      classes (x - X.d w) = classes z ∧ classes (X.d z) = 0 := by
  simpa only [add_zero] using P.iterate le_rfl a (y:=0) .empty (by simpa using e)

end Process
end HaefligerThurston.Prelim
