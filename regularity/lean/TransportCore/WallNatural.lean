import TransportCore.WallCost

/-! Naturality for arbitrary coordinate substitutions, including
projections onto the unit preserves all the support restrictions. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


lemma induced_cone (f : X → Y) (x : X) (z : Normal X) :
    induced f (cone x z) = cone (f x) (induced f z) := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps => simp

lemma induced_conify (f : X → Y) (F : Normal X →+ Normal X) (G : Normal Y →+ Normal Y)
    (h : ∀ z, induced f (F z) = G (induced f z)) (z : Normal X) :
    induced f (conify F z) = conify G (induced f z) := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps =>
    rw [conify_gen,induced_cone,h,induced_simplex,List.map_cons,conify_gen]

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
   (f : X → Z) (g : Y → W) (j : A →+ B)
   {u : Bil X Y A} {v : Bil Z W B}

lemma cut_natural (h : ∀ a b, j (u a b) = v (induced f a) (induced g b))
    (l : List (X × Y)) :
    j (cut u l) = cut v (l.map (Prod.map f g)) := by
  induction l generalizing u v with
  | nil => rw [cut,List.map_nil,cut,map_zero]
  | cons p ps ih =>
    rw [List.map_cons,cut,cut,map_add,h]
    have e := ih (u:=liftX u p.1) (v:=liftX v (f p.1))
      (fun a b => by rw [liftX_apply,h,induced_cone,liftX_apply])
    rw [e,induced_simplex,induced_simplex,List.map_singleton]
    simp only [List.map_cons,List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd]

theorem aw_natural (h : ∀ a b, j (u a b) = v (induced f a) (induced g b))
    (z : Normal (X × Y)) :
    j (aw u z) = aw v (induced (Prod.map f g) z) := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps => rw [aw_simplex,induced_simplex,aw_simplex,cut_natural f g _ h]

end

namespace Projector
variable {F : Projector X} {G : Projector Y} {P : Projector Z} {Q : Projector W}

def Respects (F : Projector X) (P : Projector Z) (f : X → Z) :=
  ∀ z, induced f (F.p z) = P.p (induced f z)

lemma Respects.join {f : X → Z} {g : Y → W} (a : Respects F P f) (b : Respects G Q g) :
    Respects (F.join G) (P.join Q) (Prod.map f g) := by
  intro z
  apply aw_natural (u:=F.weave G) (v:=P.weave Q)
  intro i j
  rw [weave_val,weave_val,←a,←b,pair_natural]

lemma Respects.homotopy {f : X → Z} (a : Respects F P f) (n : ℕ) (z : Normal X) :
    induced f (F.adjust n z) = P.adjust n (induced f z) := by
  induction n generalizing z with
  | zero => simp [adjust]
  | succ n ih =>
    rw [adjust.eq_2,adjust.eq_2]
    apply induced_conify
    intro z
    rw [remainder_eq,remainder_eq,map_sub,map_sub,a,ih,induced_chain]

end Projector
end FiniteOrderTools.Refinement.Tuples
