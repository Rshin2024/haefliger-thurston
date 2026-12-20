import TransportCore.PlaceComplexVector
import FiniteDirect.AffinePlotOrderedPrism

/-!
# The reduced integral complex for a one-vertex system of plots

A model admits restriction to arbitrary lists of vertices. The ambient
group keeps the degree in its generators. The reduced group in each
degree is the span of differences from the constant simplex.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear
open Refinement Refinement.Tuples FreeAbelianGroup

structure Model where
  obj : ℕ → Type
  base : ∀ n, obj n
  vertex : ∀ x : obj 0, x = base 0
  pull : ∀ {m n : ℕ}, obj n → (Fin (m+1) → Fin (n+1)) → obj m
  identity : ∀ {n : ℕ} (x : obj n), pull x id = x
  base_pull : ∀ {m n : ℕ} (f : Fin (m+1) → Fin (n+1)), pull (base n) f = base m
  comp : ∀ {m n k : ℕ} (x : obj n) (f : Fin (m+1) → Fin (n+1)) (g : Fin (k+1) → Fin (m+1)),
    pull (pull x f) g = pull x (f ∘ g)

namespace Model

abbrev A (M : Model) := FreeAbelianGroup (Σ n, M.obj n)

variable {M : Model} {n m k : ℕ}

def gen (x : M.obj n) : M.A := of ⟨n,x⟩
def red (x : M.obj n) := gen x - gen (M.base n)

def block (M : Model) (n : ℕ) := AddSubgroup.closure {z | ∃ x : M.obj n, z = gen x}
def grade (M : Model) (n : ℕ) := AddSubgroup.closure {z | ∃ x : M.obj n, z = red x}

lemma gen_mem (x : M.obj n) : gen x ∈ M.block n := AddSubgroup.subset_closure ⟨x,rfl⟩
lemma red_mem (x : M.obj n) : red x ∈ M.grade n := AddSubgroup.subset_closure ⟨x,rfl⟩

lemma grade_le (M : Model) (n : ℕ) : M.grade n ≤ M.block n := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  exact AddSubgroup.sub_mem _ (gen_mem x) (gen_mem _)

lemma red_base (M : Model) (n : ℕ) : red (M.base n) = 0 := sub_self _

lemma grade_zero (M : Model) : M.grade 0 = ⊥ := by
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  exact AddSubgroup.mem_bot.mpr (by rw [M.vertex x,red_base])

def dGen (M : Model) : ∀ n, M.obj n → M.A
  | 0,_ => 0
  | n+1,x => ∑ j : Fin (n+2), (-1:ℤ)^j.val • gen (M.pull x j.succAbove)

def d (M : Model) : M.A →+ M.A := lift (fun u => M.dGen u.1 u.2)

lemma d_gen (x : M.obj n) : M.d (gen x) = M.dGen n x := lift_apply_of _ _

lemma d_vertex (x : M.obj 0) : M.d (gen x) = 0 := (d_gen x).trans rfl

lemma d_succ (x : M.obj (n+1)) : M.d (gen x) =
    ∑ j : Fin (n+2), (-1:ℤ)^j.val • gen (M.pull x j.succAbove) := (d_gen x).trans rfl

lemma d_red (x : M.obj (n+1)) : M.d (red x) =
    ∑ j : Fin (n+2), (-1:ℤ)^j.val • red (M.pull x j.succAbove) := by
  simp only [red,map_sub,d_succ,base_pull,smul_sub,Finset.sum_sub_distrib]

def simplex (x : M.obj n) : Raw (Fin (n+1)) →+ M.A := draw (fun _ v => gen (M.pull x v))

lemma simplex_vector (x : M.obj n) (v : Fin (m+1) → Fin (n+1)) :
    simplex x (word (List.ofFn v)) = gen (M.pull x v) := draw_vector _ v

lemma simplex_id (x : M.obj n) : simplex x (AffinePlot.Stairs.ordered n) = gen x := by
  rw [AffinePlot.Stairs.ordered,simplex_vector,M.identity]

lemma simplex_map (x : M.obj n) (v : Fin (m+1) → Fin (n+1)) (z : Raw (Fin (m+1))) :
    simplex x (reindex v z) = simplex (M.pull x v) z := by
  rw [simplex,simplex,draw_reindex]
  simp only [M.comp]

lemma simplex_d (x : M.obj n) (z : Raw (Fin (n+1))) :
    M.d (simplex x z) = simplex x (boundary _ z) := by
  apply draw_boundary (fun _ v => gen (M.pull x v)) M.d (fun _ => d_vertex _) _ z
  intro m v
  simp only [d_succ,M.comp]

lemma d_sq (M : Model) (z : M.A) : M.d (M.d z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]
  | of u =>
    obtain ⟨n,x⟩ := u
    change M.d (M.d (gen x)) = 0
    rw [← simplex_id x,simplex_d,simplex_d,boundary_sq,map_zero]

lemma d_block {z : M.A} (h : z ∈ M.block (n+1)) : M.d z ∈ M.block n := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [d_succ]
  exact AddSubgroup.sum_mem _ (fun _ _ => AddSubgroup.zsmul_mem _ (gen_mem _) _)

lemma d_bottom {z : M.A} (h : z ∈ M.block 0) : M.d z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply (AddSubgroup.closure_le _).mpr _ h
  rintro _ ⟨x,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (d_vertex x)

lemma d_grade {z : M.A} (h : z ∈ M.grade (n+1)) : M.d z ∈ M.grade n := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [d_red]
  exact AddSubgroup.sum_mem _ (fun _ _ => AddSubgroup.zsmul_mem _ (red_mem _) _)

def complex (M : Model) : Assembly.Complex M.A where
  chain := M.grade
  d := M.d
  down _ _ h := d_grade h
  sq _ _ _ := M.d_sq _

end Model
end FiniteOrderTools.Placement.Linear
