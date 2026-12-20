import EvaluationWords
/-!
# Agreement of actual coordinate maps at arbitrary order
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Hopf
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}

abbrev Maps (ι J : Type) [Fintype ι] := Data ι J → Space ι → Space ι
def actual (G : Transform ι J) : Maps ι J := fun p => G p
def fixed (ι J : Type) [Fintype ι] : Maps ι J := fun _ => id
def points (X : Vec ι J) : Maps ι J := fun p => (change X p).fn

def Agree (n : ℕ) (G F : Maps ι J) :=
  ∀ i, ∃ f g : R ι J, (∀ p x, value x (f.val p) = G p x i) ∧
    (∀ p x, value x (g.val p) = F p x i) ∧ Cong (time ι J) n f g

variable {G F T : Maps ι J}
lemma Agree.symm (h : Agree n G F) : Agree n F G := by
  intro i
  obtain ⟨a,b,ha,hb,hc⟩ := h i
  exact ⟨b,a,hb,ha,hc.symm⟩

lemma Agree.trans (h : Agree n G F) (k : Agree n F T) : Agree n G T := by
  intro i
  obtain ⟨a,b,ha,hb,hc⟩ := h i
  obtain ⟨c,u,hd,hu,hk⟩ := k i
  have e : b = c := by
    apply Subtype.ext;funext p;apply Subtype.ext;funext x
    exact (hb p x).trans (hd p x).symm
  subst c
  exact ⟨a,u,ha,hu,hc.trans hk⟩

lemma Agree.weaken (h : Agree n G F) (e : m ≤ n) : Agree m G F := by
  intro i
  obtain ⟨a,b,ha,hb,hc⟩ := h i
  exact ⟨a,b,ha,hb,hc.weaken e⟩

lemma Agree.coords {U V : Vec ι J} (h : Close (time ι J) n U V) :
    Agree n (points U) (points V) := by
  intro i
  refine ⟨U i,V i,?_,?_,h i⟩
  · intro p x; exact (vector_value ((atData p).hom ∘ U) x i).symm
  · intro p x; exact (vector_value ((atData p).hom ∘ V) x i).symm

lemma Carries.agree {G F : Transform ι J} {Z Y : End (time ι J) n}
    (h : Carries n G Z) (k : Carries n F Y) (e : Z = Y) :
    Agree n (actual G) (actual F) := by
  intro i
  obtain ⟨a,ha,hq⟩ := h ((chart ι J).coord i)
  obtain ⟨b,hb,hp⟩ := k ((chart ι J).coord i)
  refine ⟨a,b,ha,hb,proj_eq.mp ?_⟩
  rw [hq,hp,e]

lemma Carries.rel {G : Transform ι J} (h : Carries n G 1) :
    Agree n (actual G) (fixed ι J) := h.agree (Carries.one ι J n) rfl

lemma Motion.points_perm {D : ℕ} (Φ : Motion ι J D) :
    points Φ.coords = actual Φ.perm := funext fun p => funext fun x => Φ.coordinate_value p x

lemma Motion.recovers {D : ℕ} (Φ : Motion ι J D) (U : Vec ι J)
    (h : Φ.X = normalize D n U) :
    Agree (D*(n+1)) (actual Φ.perm) (points (translate D U)) := by
  rw [← Φ.points_perm]
  exact Agree.coords (fun i => (Φ.inverse_input U h i).power)

namespace Alphabet
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms} {s t : ℝ} (P : Alphabet ι J L s n) (E : Existence ι)

def lower (hm : m ≤ n) : Alphabet ι J L s m where
  gen := P.gen
  positive := P.positive
  supported := P.supported
  bracket := fun x y i => (P.bracket x y i).weaken hm
  upper := P.upper

theorem relator (hb : BCH n ts) (ha : AssociativeOn ts L)
    {u : FreeGroup L} (hu : Exp.eval ha u = 0) :
    Agree n (actual (P.word E u)) (fixed ι J) := by
  have h := P.word_carries E hb ha u
  rw [hu,map_zero,operator_zero] at h
  exact h.rel

lemma first_order {A : Type} [CommRing A] {z x : A} (h : z ∣ x) : Cong z 1 x 0 := by
  rwa [Cong,pow_one,sub_zero]

theorem high (hn : 1 ≤ n) (hb : BCH n ts) (ha : AssociativeOn ts L)
    (u : FreeGroup L) : Agree 1 (actual (P.word E u)) (fixed ι J) := by
  have h := (P.lower hn).word_carries E (hb.down hn) ha u
  have he (x : L) : Close (time ι J) 1 ((P.lower hn).gen x) 0 := by
    intro i;exact first_order (A:=R ι J) (P.positive x i)
  rw [operator_close (he _),operator_zero] at h
  exact h.rel

theorem matched (Q : Alphabet ι J M t m) (hle : n ≤ m) (x : L) (y : M)
    (h : Close (time ι J) n (P.gen x) (Q.gen y)) :
    Agree n (actual (P.render E x)) (actual (Q.render E y)) :=
  (P.carries E x).agree ((Q.lower hle).carries E y) (operator_close h)

end Alphabet
end HaefligerThurston.Evaluation
