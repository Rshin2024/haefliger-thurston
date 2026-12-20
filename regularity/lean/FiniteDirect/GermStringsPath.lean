import FiniteDirect.Order
import FiniteDirect.GermStringsLink

/-!
# Composable strings of germs in adjacent coordinates

The usual nerve has k arrows, with all k+1 source and target vertices
kept explicitly. The topology is that of the indicated subspace of
a finite product, including degree zero.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Paths (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  {x : (IX k → E) × (Fin k → Arrow E) //
    ∀ i, src (x.2 i) = x.1 i.castSucc ∧ tgt (x.2 i) = x.1 i.succ}

def edges (x : Strings E k) : Paths E k :=
  ⟨(x.val.1,fun i => x.val.2 i.castSucc i.succ),
    fun i => ⟨x.property.source i.castSucc i.succ,x.property.target i.castSucc i.succ⟩⟩

def step (x : Paths E k) (i : Fin k) : Link (x.val.1 i.castSucc) (x.val.1 i.succ) :=
  ⟨x.val.2 i,(x.property i).1,(x.property i).2⟩

def entry (x : Strings E k) (i j : IX k) : Link (x.val.1 i) (x.val.1 j) :=
  ⟨x.val.2 i j,x.property.source i j,x.property.target i j⟩

lemma entry_product (x : Strings E k) (i j l : IX k) :
    (entry x i j).follow (entry x j l) = entry x i l :=
  Link.ext (unique_product (Link.witness _ _) (x.property.product i j l))

def leg (x : Paths E k) : ∀ i : IX k, Link (x.val.1 0) (x.val.1 i) :=
  Fin.induction (motive := fun i => Link (x.val.1 0) (x.val.1 i))
    (Link.stay _) (fun i p => p.follow (step x i))

lemma leg_zero (x : Paths E k) : leg x 0 = Link.stay _ := rfl

lemma leg_succ (x : Paths E k) (i : Fin k) :
    leg x i.succ = (leg x i.castSucc).follow (step x i) :=
  Fin.induction_succ ..

def expand (x : Paths E k) : Strings E k :=
  ⟨(x.val.1,fun i j => ((leg x i).ratio (leg x j)).val),
    fun _ _ => Link.start _,fun _ _ => Link.finish _,
    fun i => congrArg Link.val (Link.ratio_self (leg x i)),
    fun i j l => Link.ratio_witness (leg x i) (leg x j) (leg x l)⟩

lemma leg_edges (x : Strings E k) (i : IX k) : leg (edges x) i = entry x 0 i := by
  induction i using Fin.induction with
  | zero => exact Link.ext (x.property.identity _).symm
  | succ i ih =>
    rw [leg_succ,ih]
    exact entry_product _ _ _ _

lemma expand_edges (x : Strings E k) : expand (edges x) = x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i j
  change ((leg (edges x) i).ratio (leg (edges x) j)).val = _
  rw [leg_edges,leg_edges,←entry_product x 0 i j]
  exact congrArg Link.val (Link.ratio_follow (entry x 0 i) (entry x i j))

lemma edges_expand (x : Paths E k) : edges (expand x) = x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  change ((leg x i.castSucc).ratio (leg x i.succ)).val = _
  rw [leg_succ,Link.ratio_follow]
  rfl

def germEquiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Strings E k ≃ Paths E k := ⟨edges,expand,expand_edges,edges_expand⟩

lemma edges_cont (k : ℕ) : Continuous (edges (E:=E) (k:=k)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.succ).comp ((continuous_apply i.castSucc).comp
      continuous_subtype_val.snd))

lemma leg_cont (i : IX k) : Continuous (fun x : Paths E k => (leg x i).val) := by
  induction i using Fin.induction with
  | zero => exact continuous_unit.comp ((continuous_apply 0).comp continuous_subtype_val.fst)
  | succ i ih =>
    simp only [leg_succ]
    exact Link.follow_cont (a:=fun x : Paths E k => leg x i.castSucc)
      (b:=fun x => step x i) ih ((continuous_apply i).comp continuous_subtype_val.snd)

lemma expand_cont (k : ℕ) : Continuous (expand (E:=E) (k:=k)) := by
  apply Continuous.subtype_mk
  refine continuous_subtype_val.fst.prodMk (continuous_pi fun i => continuous_pi fun j => ?_)
  exact Link.ratio_cont (a:=fun x : Paths E k => leg x i)
    (b:=fun x => leg x j) (leg_cont i) (leg_cont j)

def germHomeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Strings E k ≃ₜ Paths E k where
  toEquiv := germEquiv E k
  continuous_toFun := edges_cont k
  continuous_invFun := expand_cont k

lemma edges_restrict (v : IX m → IX k) (x : Strings E k) (i : Fin m) :
    (edges (restrictΓ E v x)).val.2 i = x.val.2 (v i.castSucc) (v i.succ) := rfl

lemma vertices_restrict (v : IX m → IX k) (x : Strings E k) :
    (edges (restrictΓ E v x)).val.1 = x.val.1 ∘ v := rfl

end Nerve
end FiniteOrderTools.FiniteGerms
