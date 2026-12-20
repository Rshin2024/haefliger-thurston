import TransportCore.PlaceComplex

/-!
# Functoriality and reduction for the plot assembly complex
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Model
open Refinement FreeAbelianGroup

variable {M N L : Model} {n : ℕ} {B : Type} [AddCommGroup B]

def extend (f : ∀ n, M.obj n → B) : M.A →+ B :=
  lift (fun u => f u.1 u.2)

@[simp] lemma extend_gen (f : ∀ n, M.obj n → B) (x : M.obj n) :
    extend f (gen x) = f n x := lift_apply_of _ _

lemma on_gen {f g : M.A →+ B} (z : M.A) (h : ∀ n (x : M.obj n), f (gen x) = g (gen x)) :
    f z = g z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | of x => exact h x.1 x.2

def clean (M : Model) : M.A →+ M.A := extend (fun _ x => red x)

@[simp] lemma clean_gen (x : M.obj n) : M.clean (gen x) = red x := extend_gen _ x

lemma clean_red (x : M.obj n) : M.clean (red x) = red x := by
  rw [red,map_sub,clean_gen,clean_gen,red_base,sub_zero]
  rfl

lemma clean_grade {z : M.A} (h : z ∈ M.grade n) : M.clean z = z := by
  apply eq_of_span (f:=M.clean) (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨x,rfl⟩
  exact clean_red x

lemma clean_block {z : M.A} (h : z ∈ M.block n) : M.clean z ∈ M.grade n := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [clean_gen]
  exact red_mem _

lemma clean_d (M : Model) (z : M.A) : M.clean (M.d z) = M.d (M.clean z) := by
  apply on_gen (f:=M.clean.comp M.d) (g:=M.d.comp M.clean)
  rintro (_|n) x
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d_vertex,map_zero,clean_gen,
      M.vertex x,red_base,map_zero]
  · simp only [AddMonoidHom.comp_apply,clean_gen,d_succ,d_red,map_sum,map_zsmul]

structure Map (M N : Model) where
  f : ∀ {n}, M.obj n → N.obj n
  based : ∀ n, f (M.base n) = N.base n
  pull : ∀ {n m} (x : M.obj n) (v : Fin (m+1) → Fin (n+1)),
    f (M.pull x v) = N.pull (f x) v

namespace Map

variable (F : Map M N)

def linear : M.A →+ N.A := extend (fun _ x => gen (F.f x))

@[simp] lemma linear_gen (x : M.obj n) : F.linear (gen x) = gen (F.f x) := extend_gen _ x

lemma linear_red (x : M.obj n) : F.linear (red x) = red (F.f x) := by
  rw [red,red,map_sub,linear_gen,linear_gen,F.based]

lemma grade {z : M.A} (h : z ∈ M.grade n) : F.linear z ∈ N.grade n := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [F.linear_red]
  exact red_mem _

lemma commute (z : M.A) : N.d (F.linear z) = F.linear (M.d z) := by
  apply on_gen (f:=N.d.comp F.linear) (g:=F.linear.comp M.d)
  rintro (_|n) x
  · simp only [AddMonoidHom.comp_apply,F.linear_gen,d_vertex,map_zero]
  · simp only [AddMonoidHom.comp_apply,F.linear_gen,d_succ,map_sum,map_zsmul,F.pull]

def chain : Assembly.ChainMap M.complex N.complex where
  f := F.linear
  grade _ _ h := F.grade h
  commute _ _ _ := F.commute _

lemma chain_red (x : M.obj n) : F.chain.f (red x) = red (F.f x) := F.linear_red x

def comp (G : Map N L) (F : Map M N) : Map M L where
  f x := G.f (F.f x)
  based n := by rw [F.based,G.based]
  pull x v := by rw [F.pull,G.pull]

lemma comp_linear (G : Map N L) (z : M.A) :
    (G.comp F).linear z = G.linear (F.linear z) := by
  apply on_gen (g:=G.linear.comp F.linear)
  intro n x
  rw [AddMonoidHom.comp_apply,linear_gen,linear_gen,linear_gen]
  rfl

end Map
end FiniteOrderTools.Placement.Linear.Model
