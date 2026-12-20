import TransportCore.DiagramRecipe

/-! The projection to vertex tuples and the parity operator. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


def vertexRecipe (π : G → A) : Recipe π (Normal G) where
  run F := induced F.vertex
  nat F f z := (induced_comp F.vertex f z).symm

def P (π : G → A) := (vertexRecipe π).map

lemma vertex_draw (F : Family π X) (z : Normal X) :
    P π (draw F z) = induced F.vertex z := Recipe.on_draw (vertexRecipe π) F z

lemma projection_d (z : Chains π) : d G (P π z) = P π (D π z) := by
  refine congrArg (fun f : Chains π →+ Normal G => f z)
    (show (d G).comp (P π) = (P π).comp (D π) from ?_)
  apply Diagram.ext
  intro Y F t
  simp only [AddMonoidHom.comp_apply,vertex_draw,d_draw,induced_chain]

lemma induced_twist (f : X → Y) (v : Normal X) :
    induced f (twist X v) = twist Y (induced f v) := by
  induction v using normal_induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | neg _ ih => simp only [map_neg,ih]
  | init x xs =>
    rw [twist_simplex,sign_natural,twist_grade (induced_level f (gen_degree x xs))]

def parityRecipe (π : G → A) : Recipe π (Chains π) where
  run F := (draw F).comp (twist _)
  nat F f z := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,draw_pull,induced_twist]

def parity (π : G → A) := (parityRecipe π).map

lemma parity_draw (F : Family π X) (a : Normal X) :
    parity π (draw F a) = draw F (twist X a) := Recipe.on_draw _ _ _

lemma parity_d (a : Chains π) : D π (parity π a) = -parity π (D π a) := by
  induction a using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik,neg_add]
  | neg _ ih => simp only [map_neg,ih]
  | init n F => rw [parity_draw,d_draw,d_draw,parity_draw,twist_boundary,map_neg]

lemma twice (a : Chains π) : parity π (parity π a) = a := by
  induction a using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | neg _ ih => simp only [map_neg,ih]
  | init n F => rw [parity_draw,parity_draw,twist_twice]

lemma projection_parity (z : Chains π) :
    P π (parity π z) = twist G (P π z) := by
  induction z using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | neg _ ih => simp only [map_neg,ih]
  | init n F => rw [parity_draw,vertex_draw,vertex_draw,induced_twist]

end FiniteOrderTools.Diagram
