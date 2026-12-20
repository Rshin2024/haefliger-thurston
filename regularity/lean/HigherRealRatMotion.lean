import HigherRealRatPoincare

/-! Homogeneous group cochains with coefficients carrying a right action.
A cochain is equivariant when simultaneous left translation of vertices
and pullback of its value leaves it unchanged. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Homogeneous

structure Motion (G A : Type) [Group G] [AddCommGroup A] [Module ℚ A] where
  tr : G → A →ₗ[ℚ] A
  unit : ∀ a, tr 1 a = a
  mul : ∀ g h a, tr g (tr h a) = tr (h*g) a

variable {X Y A B G N : Type} [Group G] [Group N] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] {n : ℕ}

def post (l : A →ₗ[ℚ] B) : C X A n →ₗ[ℚ] C X B n where
  toFun f v := l (f v)
  map_add' _ _ := funext fun _ => map_add l _ _
  map_smul' c _ := funext fun _ => map_smul l c _

lemma post_apply (l : A →ₗ[ℚ] B) (f : C X A n) (v : Vec X n) : post l f v = l (f v) := rfl

lemma δ_post (l : A →ₗ[ℚ] B) (f : C X A n) : δ (post l f) = post l (δ f) := by
  ext v
  simp only [δ_apply,post_apply,map_sum,map_zsmul]

lemma post_pull (l : A →ₗ[ℚ] B) (u : X → Y) (f : C Y A n) :
    post l (pull u f) = pull u (post l f) := rfl

lemma post_prism (l : A →ₗ[ℚ] B) (u v : X → Y) (f : C Y A (n+1)) :
    post l (prism u v n f) = prism u v n (post l f) := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    apply ins_ext
    intro x
    have he {Z : Type} {k : ℕ} (z : Z) (q : C Z A (k+1)) :
        ins z (post l q) = post l (ins z q) := rfl
    rw [he,ins_prism,map_sub,ih,ins_prism,he]
    rfl

namespace Motion
variable (T : Motion G A)

def along (p : N →* G) : Motion N A where
  tr x := T.tr (p x)
  unit a := by rw [map_one,T.unit]
  mul x y a := by rw [map_mul,T.mul]

def move (g : G) : C G A n →+ C G A n :=
  (post (T.tr g)).toAddMonoidHom.comp (pull (L g))

lemma move_apply (g : G) (f : C G A n) (v : Vec G n) :
    T.move g f v = T.tr g (f (L g ∘ v)) := rfl

lemma move_one (f : C G A n) : T.move 1 f = f := by
  ext v; rw [move_apply,T.unit,show L (1:G) ∘ v = v by ext;simp [L]]

lemma move_mul (g h : G) (f : C G A n) : T.move g (T.move h f) = T.move (h*g) f := by
  ext v; rw [move_apply,move_apply,T.mul,move_apply]
  congr 2;ext;simp [L,mul_assoc]

lemma δ_move (g : G) (f : C G A n) : δ (T.move g f) = T.move g (δ f) := by
  change δ (post _ (pull _ _)) = _
  rw [δ_post,δ_pull];rfl

def Equivariant (f : C G A n) := ∀ g, T.move g f = f

def Exact (f : C G A (n+1)) := ∃ b, T.Equivariant b ∧ δ b = f

def Acyclic (n : ℕ) := ∀ f : C G A (n+1), T.Equivariant f → δ f = 0 → T.Exact f

variable {T}

lemma Equivariant.eval {f : C G A n} (h : T.Equivariant f) (g : G) (v : Vec G n) :
    T.tr g (f (L g ∘ v)) = f v := congrFun (h g) v

lemma Equivariant.sub {f b : C G A n} (h : T.Equivariant f) (k : T.Equivariant b) :
    T.Equivariant (f-b) := fun g => by rw [map_sub,h,k]

lemma Equivariant.closed {f : C G A n} (h : T.Equivariant f) :
    T.Equivariant (δ f) := fun g => by rw [← T.δ_move,h]

lemma Equivariant.restrict {f : C G A n} (h : T.Equivariant f) (j : N →* G) :
    (T.along j).Equivariant (pull j f) := by
  intro a;ext v
  have he : j ∘ (L a ∘ v) = L (j a) ∘ (j ∘ v) := funext fun i => map_mul _ _ _
  rw [move_apply,pull_apply,he]
  exact h.eval _ _

/-- Extend a cochain on a set of tuples to an equivariant one by
recentering on the first vertex. -/
def normalize (T : Motion G A) (f : C G A (n+1)) : C G A (n+1) :=
  fun v => T.tr (v 0)⁻¹ (f (L (v 0)⁻¹ ∘ v))

lemma equiv_normalize (T : Motion G A) (f : C G A (n+1)) : T.Equivariant (T.normalize f) := by
  intro g;ext v
  rw [move_apply,normalize,normalize,T.mul]
  have he : L (L g (v 0))⁻¹ ∘ (L g ∘ v) = L (v 0)⁻¹ ∘ v := by
    ext;simp [L,mul_assoc]
  rw [Function.comp_apply,he]
  simp [L,mul_assoc]

end Motion
end HaefligerThurston.RationalCE
