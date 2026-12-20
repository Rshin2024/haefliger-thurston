"""Replay the classification for each codimension and order as independent goals on plain-text exports, with five controls.

This is an optional independent check. Use the object directory
created by verify.py --objects after that command has completed.
The output directory must be new. No network access or package installation
is performed by this program. Use Python 3.9+ on macOS or Linux.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DECLS = ["RegularityProfile.classification","RegularityProfile.sphere_classification","RegularityProfile.first_failure","RegularityProfile.rank_at_finite","RegularityProfile.at_one","RegularityProfile.smooth_result","RegularityProfile.smooth_extensions","RegularityProfile.no_smoothing","RegularityProfile.pointwise","RegularityProfile.every_pair","RegularityProfile.sphere_pair","RegularityProfile.refutation","RegularityProfile.through_succ","RegularityProfile.by_dimension","RegularityProfile.by_dimension_extensions","RegularityProfile.first_obstruction","RegularityProfile.obstruction_map","RegularityProfile.plane","RegularityProfile.plane_spheres","RegularityProfile.finite_lower","RegularityProfile.sharp","RegularityProfile.sharp_rank","RegularityProfile.exact_extensions","RegularityProfile.sharp_family","RegularityProfile.change_regularities","RegularityProfile.zero_contractible","RegularityProfile.zero_extends","RegularityProfile.with_zero","RegularityProfile.exact_first","RegularityProfile.exact_rank","RegularityProfile.exact_homology","RegularityProfile.first_possible","RegularityProfile.exact_through","RegularityProfile.exact_extensions_at","RegularityProfile.exact_spheres","RegularityProfile.change_of_order","FinitePerfect.literal","FinitePerfect.factor_line"]
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
COMPARE = ['con-leche', 'con-ron']
OTHERS = ['nanoda_bin', 'leanchecker', 'leanchecker-paranoid']
REV = '274ed6d67d9b226c557813b9ce437574cccdce11'
GOALS = """import Uniform.Forget
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.SetTheory.Cardinal.Arithmetic

/- These are proposed *types* in the isolated question project.
   The proof project never imports this module. -/
noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct

axiom classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔ r = 1 ∨ r = ⊤

axiom sphere_classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),Fiber r hr n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Fiber r hr n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔ r = 1 ∨ r = ⊤

axiom first_failure (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) (2*d)) :
    (∀ i : ℕ, i < 2*d+2 → Subsingleton (π_ i (@Framed (finite d) (2*d)) x)) ∧
    Nontrivial (π_ (2*d+2) (@Framed (finite d) (2*d)) x) ∧
    #(π_ (2*d+2) (@Framed (finite d) (2*d)) x) = 2 ^ ℵ₀

axiom rank_at_finite (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) (2*d)) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (2*d+2) (@Framed (finite d) (2*d)) x))
      = 2 ^ ℵ₀

axiom at_one (n : ℕ) (hn : 0 < n) (x : Fiber 1 le_rfl n) (i : ℕ) :
    Subsingleton (π_ i (Fiber 1 le_rfl n) x)

axiom smooth_result : ConnectedInRange ⊤ le_top

axiom smooth_extensions : SphereProperty ⊤ le_top

axiom no_smoothing (d : ℕ) (hd : 0 < d) :
    ∃ f : (ℕ → Bool) → C(Sphere (2*d+2),@Framed (finite d) (2*d)),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere (2*d+2),Fiber ⊤ le_top (2*d)),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top (2*d)).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos (2*d)).comp (f a))

axiom pointwise (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r)
    (x : Fiber r hr n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤

axiom every_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : Fiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤

axiom sphere_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),Fiber r hr n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Fiber r hr n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
    n = 1 ∨ r = 1 ∨ r = ⊤

axiom refutation :
    ¬ ∀ n : ℕ, 0 < n → ∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)

axiom through_succ (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) (hn : 0 < n)
    (x : Fiber r hr n) (i : ℕ) (hi : i ≤ n+1) :
    Subsingleton (π_ i (Fiber r hr n) x)

axiom by_dimension (n : ℕ) (hn : 0 < n) :
    (∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔ n = 1

axiom by_dimension_extensions (n : ℕ) (hn : 0 < n) :
    (∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(Sphere i,Fiber r hr n), Bounds f) ↔ n = 1

axiom first_obstruction (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ k : ℕ, n+2 ≤ k ∧ k ≤ 2*n ∧
      (∀ x : @Framed (finite d) n, ∀ i : ℕ, i < k →
          Subsingleton (π_ i (@Framed (finite d) n) x)) ∧
      (∀ x : @Framed (finite d) n, Nontrivial (π_ k (@Framed (finite d) n) x)) ∧
      (∀ i : ℕ, i < k → ∀ f : C(Sphere i,@Framed (finite d) n), Bounds f) ∧
      ∃ f : C(Sphere k,@Framed (finite d) n), ¬Bounds f

axiom obstruction_map (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ k : ℕ, n+2 ≤ k ∧ k ≤ 2*n ∧
      ∃ f : C(Sphere k,@Framed (finite d) n), ¬Bounds f ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬f.Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos n).comp f)

axiom plane (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) 2) :
    (∀ i : ℕ, i < 4 → Subsingleton (π_ i (@Framed (finite d) 2) x)) ∧
    Nontrivial (π_ 4 (@Framed (finite d) 2) x) ∧
    #(π_ 4 (@Framed (finite d) 2) x) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (@Framed (finite d) 2) x)) = 2 ^ ℵ₀

axiom plane_spheres (d : ℕ) (hd : 0 < d) :
    ∃ f : (ℕ → Bool) → C(Sphere 4,@Framed (finite d) 2),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere 4,Fiber ⊤ le_top 2),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top 2).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos 2).comp (f a))

axiom finite_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (x : @Framed (finite d) n) (i : ℕ) (hi : i ≤ n+(n-1)/d) :
    Subsingleton (π_ i (@Framed (finite d) n) x)

axiom sharp (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (x : @Framed (finite d) n) :
    (∀ i : ℕ, i < n+((n-1)/d+1) → Subsingleton (π_ i (@Framed (finite d) n) x)) ∧
    Nontrivial (π_ (n+((n-1)/d+1)) (@Framed (finite d) n) x) ∧
    #(π_ (n+((n-1)/d+1)) (@Framed (finite d) n) x) = 2 ^ ℵ₀

axiom sharp_rank (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (x : @Framed (finite d) n) (k : ℕ) (hk : k = n+((n-1)/d+1))
    [Nontrivial (Fin k)] :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (@Framed (finite d) n) x)) = 2 ^ ℵ₀

axiom exact_extensions (d n N : ℕ) (hd : 0 < d) (hn : 2*d ≤ n) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Sphere i,@Framed (finite d) n), Bounds f) ↔
      N < n+((n-1)/d+1)

axiom sharp_family (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (k : ℕ) (hk : k = n+((n-1)/d+1)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,@Framed (finite d) n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬ Bounds (f a)

axiom change_regularities (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (k : ℕ) (hk : k = n+((n-1)/d+1)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,@Framed (finite d) n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos n).comp (f a)) ∧
        ∀ c : ℕ, 0 < c → k ≤ n+(n-1)/c →
          ∀ h : (finite c).val ≤ (finite d).val,
            Bounds ((forget (hr:=(finite c).pos) (hs:=(finite d).pos) h n).comp (f a))

axiom zero_contractible (r : ℕ∞) (hr : 1 ≤ r) :
    ContractibleSpace (Fiber r hr 0)

axiom zero_extends (r : ℕ∞) (hr : 1 ≤ r) (i : ℕ) (f : C(Sphere i,Fiber r hr 0)) :
    Bounds f

axiom with_zero (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : Fiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤

axiom exact_first (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    (∀ i : ℕ, i < n + max 2 ((n-1)/(r-1)+1) → Subsingleton (π_ i (Fiber r h n) x)) ∧
    Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber r h n) x) ∧
    #(π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber r h n) x) = 2 ^ ℵ₀

axiom exact_rank (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1))
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (Fiber r h n) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (Fiber r h n) x)) = 2 ^ ℵ₀ ∧
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k (Fiber r h n) x),
      Function.Injective L

axiom exact_homology (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, 0 < i → i < n + max 2 ((n-1)/(r-1)+1) →
      CategoryTheory.Limits.IsZero ((TopCat.toSSet.obj (TopCat.of (Fiber r h n))).homology
        (ModuleCat.of ℤ ℤ) i)) ∧
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (Fiber r h n))).homology
      (ModuleCat.of ℤ ℤ) (n + max 2 ((n-1)/(r-1)+1))) = 2 ^ ℵ₀

axiom first_possible (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    Nontrivial (π_ (n+2) (Fiber r h n) x) ↔ n ≤ 2*(r-1)

axiom exact_through (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (Fiber r h n) x)) ↔
      N < n + max 2 ((n-1)/(r-1)+1)

axiom exact_extensions_at (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Sphere i,Fiber r h n), Bounds f) ↔
      N < n + max 2 ((n-1)/(r-1)+1)

axiom exact_spheres (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,Fiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬Bounds (f a)

axiom change_of_order (n r k : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,Fiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬(f a).Homotopic ((forget (hr:=h) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=h) h n).comp (f a)) ∧
        ∀ s : ℕ, 2 ≤ s → k < n + max 2 ((n-1)/(s-1)+1) →
          ∀ hs : 1 ≤ (s : ℕ∞), ∀ he : (s : ℕ∞) ≤ (r : ℕ∞),
            Bounds ((forget (hr:=hs) (hs:=h) he n).comp (f a))

end RegularityProfile

namespace FinitePerfect
open Equiv

axiom literal (r : ℕ) (hr : 1 ≤ r) :
    ∃ G : Subgroup (Perm ℝ),
      (∀ f : Perm ℝ, f ∈ G ↔ HasCompactSupport ((f : ℝ → ℝ) - id) ∧
        ContDiff ℝ r (f : ℝ → ℝ) ∧ ContDiff ℝ r (f.symm : ℝ → ℝ)) ∧
      commutator G = ⊤ ∧ IsSimpleGroup G

axiom factor_line (f : Perm ℝ) (hs : HasCompactSupport ((f : ℝ → ℝ) - id))
    (hf : ContDiff ℝ 2 (f : ℝ → ℝ)) (hi : ContDiff ℝ 2 (f.symm : ℝ → ℝ)) :
    ∃ L : List (Perm ℝ × Perm ℝ),
      (L.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = f ∧
      ∀ p ∈ L, ∀ h ∈ [p.1,p.2], HasCompactSupport ((h : ℝ → ℝ) - id) ∧
        ContDiff ℝ 2 (h : ℝ → ℝ) ∧ ContDiff ℝ 2 (h.symm : ℝ → ℝ)

end FinitePerfect
"""

def digest(p):
    md = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1<<20), b''):
            md.update(b)
    return md.hexdigest()

def require(flag, why):
    if not flag:
        raise RuntimeError(why)

COMPILER_REV = '3447a668783dbce1a8fdb97101dd067687b2b418'
CHECKER_REV = '6be762c4573d467cf3159beda61a8e74cc269a36'
EXPORTER_REV = 'b18d673bd29b476466a51a3be1012df2ed322b10'
LEAN4LEAN_REV = '0048ed71e784ecb5344de3c056cc415e8564f016'

def git_state(directory):
    def git(*args):
        return subprocess.check_output(['git','-C',directory,*args], text=True).strip()
    return {'head':git('rev-parse','HEAD'),
            'tracked_clean':not git('status','--porcelain','--untracked-files=no')}

def check_build(objects):
    src = sorted(ROOT / (n.replace('.', '/')+'.lean') for n in json.loads((ROOT/'sources.json').read_text()))
    names = {f.relative_to(ROOT).with_suffix('') for f in src}
    actual = {p.relative_to(objects).with_suffix('') for p in objects.glob('**/*.olean')}
    require(Path('Goals') not in names and Path('CoreGoals') not in names, 'Challenge module in the solution')
    require(names == actual, 'Use a dedicated --objects directory from a full clean build')
    records = []
    h = hashlib.sha256()
    z = hashlib.sha256()
    for p in src:
        obj = objects/p.relative_to(ROOT).with_suffix('.olean')
        require(obj.is_file() and not obj.is_symlink(), 'Missing or linked object '+p.stem)
        require(obj.stat().st_mtime_ns >= p.stat().st_mtime_ns, 'Older object '+p.stem)
        row = (p.relative_to(ROOT).as_posix(),digest(p),obj.relative_to(objects).as_posix(),digest(obj))
        for alg,n,d in [(h,row[0],row[1]),(z,row[2],row[3])]:
            alg.update(n.encode()+b'\0'+bytes.fromhex(d))
        records.append('\t'.join(row))
    return {'source_files':len(src),'source_sha256':h.hexdigest(),'objects_sha256':z.hexdigest()},records

def parse():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ['mathlib', 'objects', 'sysroot', 'exporter', 'checkers', 'out']:
        p.add_argument('--'+opt, required=True, type=Path)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--lean4lean', type=Path, help='Optional matching executable for object replay')
    return p.parse_args()

def main():
    args = parse()
    require(args.workers > 0, 'Need a positive number of workers')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lib = args.mathlib.resolve()
    objects = args.objects.resolve()
    tool = args.sysroot.resolve()
    export = args.exporter.resolve()
    check = args.checkers.resolve()
    require(objects.is_dir() and (objects/'Result/Exact.olean').exists(), 'Missing proof objects')
    require((objects/'Uniform/Question.olean').exists(), 'Missing Uniform/Question.olean')
    require((objects/'Uniform/Forget.olean').exists(), 'Missing Uniform/Forget.olean')
    require(not (objects/'Goals.olean').exists(), 'Keep challenge and proof objects separate')
    print('Checking source and object inventories', flush=True)
    inventory,records = check_build(objects)
    (out/'inventory.tsv').write_text('source\tsourceSHA256\tobject\tobjectSHA256\n'+'\n'.join(records)+'\n')
    state = git_state(lib)
    require(state['tracked_clean'], 'Mathlib has tracked changes')
    head = state['head']
    require(head == REV, 'Mathlib revision mismatch')
    libs = [lib / '.lake/build/lib/lean']
    libs.extend(sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean')))
    if lib.parent.name == 'packages':
        libs.extend(sorted(p for p in lib.parent.glob('*/.lake/build/lib/lean') if p not in libs))
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    env['LEAN_NUM_THREADS'] = str(args.workers)
    def setup(sysroot):
        return dict(env, LEAN_SYSROOT=str(sysroot),
                    PATH=str(sysroot/'bin')+os.pathsep+env['PATH'])
    outer = setup(check)
    build = setup(tool)
    build['LEAN_PATH'] = os.pathsep.join(map(str, [objects, *libs]))
    compiler = tool/'bin/lean'
    def version(sysroot):
        return subprocess.check_output([sysroot/'bin/lean','--version'],
                                       text=True, env=setup(sysroot)).strip()
    report = dict(lean=version(tool), checkers=version(check), mathlib=head,
                  os=platform.system(), arch=platform.machine(), workers=args.workers,
                  targets=DECLS, exporter_sha256=digest(export), tools={}, steps={},
                  status='started')
    require('version 4.34.0-rc1,' in report['lean'] and COMPILER_REV in report['lean'],
            'Unexpected project compiler')
    require('version 4.37.1,' in report['checkers'] and CHECKER_REV in report['checkers'],
            'Unexpected checker toolchain')
    report['inventory'] = inventory
    report['inventory_sha256'] = digest(out/'inventory.tsv')
    report['packages'] = {d.parents[3].name:git_state(d.parents[3]) for d in libs[1:]}
    report['exporter_source_revision_for_reproduction'] = EXPORTER_REV
    for name in COMPARE+OTHERS:
        report['tools'][name] = digest(check/'bin'/name)
    def save():
        (out/'results.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    save()
    def run(name, cmd, environment, cwd=out, target=None, expected=0, messages=()):
        print('Starting', name, flush=True)
        start = time.monotonic()
        path = out/(name+'.log')
        with path.open('xb') as log:
            if target is None:
                proc = subprocess.run(cmd, env=environment, cwd=cwd, stdout=log, stderr=log)
            else:
                with target.open('xb') as f:
                    proc = subprocess.run(cmd, env=environment, cwd=cwd, stdout=f, stderr=log)
        item = dict(exit=proc.returncode, seconds=round(time.monotonic()-start,2),
                    expected_exit=expected, log_sha256=digest(path))
        report['steps'][name] = item
        save()
        require(proc.returncode == expected, 'Unexpected exit status, see '+str(path))
        if messages:
            data = path.read_text(errors='replace')
            for token in messages:
                require(token in data, 'Missing evidence '+token+' in '+str(path))
        if target:
            with target.open('rb') as f:
                meta = json.loads(f.readline())['meta']
            require(meta['lean']['githash']==COMPILER_REV and meta['format']['version']=='3.1.0',
                    'Unexpected export format or compiler')
            require(meta['exporter']=={'name':'lean4export','version':'3.1.0'},
                    'Unexpected exporter metadata')
            item['header'] = meta
            item['export_bytes'] = target.stat().st_size
            item['export_sha256'] = digest(target)
        item['passed'] = True
        save()
        print('Pass', name, item['seconds'], 's',flush=True)

    # Build the question in isolation with no solution directory on the
    # search path. Only uniform space and forgetful map files are read.
    claim = out/'claim'
    claim.mkdir()
    local = ['Uniform.Question','Uniform.ForgetGerms','Uniform.ForgetSpace',
             'Uniform.ForgetWitness','Uniform.Forget']
    claim_env = dict(build, LEAN_PATH=os.pathsep.join(map(str, [claim,*libs])))
    for mod in local:
        stem=mod.replace('.', '/')
        path = ROOT/(stem+'.lean')
        dest=claim/(stem+'.lean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(path.read_bytes())
        run('claim-'+mod, [compiler, '-DwarningAsError=true', '-o', stem+'.olean', stem+'.lean'],
            claim_env, cwd=claim)
    (claim/'CoreGoals.lean').write_text(GOALS)
    run('goals', [compiler, '-DwarningAsError=true', '-o','CoreGoals.olean','CoreGoals.lean'],
        claim_env, cwd=claim)
    run('challenge', [export, 'CoreGoals', '--', *DECLS], claim_env, cwd=claim,
        target=out/'Challenge.ndjson')
    run('solution', [export,'Result.Exact','--',*DECLS], build, cwd=objects,
        target=out/'Solution.ndjson')

    # Replace the nontrivial degree 2d+2 by the vanishing degree 2d+1.
    negative = out/'negative'
    negative.mkdir()
    require(GOALS.count("Nontrivial (π_ (2*d+2) ") == 1, "Missing dimension to change")
    changed = GOALS.replace("Nontrivial (π_ (2*d+2) ", "Nontrivial (π_ (2*d+1) ")
    (negative/'CoreGoals.lean').write_text(changed)
    neg = dict(claim_env, LEAN_PATH=str(negative)+os.pathsep+claim_env['LEAN_PATH'])
    run('negative-CoreGoals', [compiler,'-DwarningAsError=true','-o','CoreGoals.olean',
        'CoreGoals.lean'], neg,cwd=negative)
    run('negative-export', [export,'CoreGoals','--',*DECLS],
        neg,cwd=negative,target=negative/'Challenge.ndjson')
    with (out/'Challenge.ndjson').open('rb') as a, (negative/'Challenge.ndjson').open('rb') as b:
        from itertools import zip_longest
        report['control_lines_different'] = sum(x != y for x,y in zip_longest(a,b))
    require(report['control_lines_different'] > 0, 'Missing dimension change')
    report['changed_source'] = 'Replace nontrivial pi_(2d+2) by nontrivial pi_(2d+1) in exactly one goal'
    save()

    # Change only the conclusion of the connectivity classification.
    wrong = out/'wrong-order'
    wrong.mkdir()
    require(GOALS.count('↔ r = 1') == 2, 'Missing classifications')
    altered = GOALS.replace('↔ r = 1','↔ r = 2',1)
    require('↔ r = 2' in altered.split('axiom classification (')[1].split('axiom ')[0],
            'Expected to change only RegularityProfile.classification')
    (wrong/'CoreGoals.lean').write_text(altered)
    env2 = dict(claim_env, LEAN_PATH=str(wrong)+os.pathsep+claim_env['LEAN_PATH'])
    run('order-CoreGoals', [compiler, '-DwarningAsError=true', '-o',
        'CoreGoals.olean','CoreGoals.lean'],env2,cwd=wrong)
    run('order-export',[export,'CoreGoals','--',*DECLS],env2,cwd=wrong,
        target=wrong/'Challenge.ndjson')
    require(digest(wrong/'Challenge.ndjson') != digest(out/'Challenge.ndjson'),
            'Order control did not change')
    report['second_control'] = 'Change r = 1 to r = 2 only in RegularityProfile.classification'
    save()

    # Further controls exercise both the pairwise answer and a literal product.
    left,right=GOALS.split("axiom every_pair (")
    dimension=left+"axiom every_pair ("+right.replace("n = 1 ∨ r = 1 ∨ r = ⊤","n = 2 ∨ r = 1 ∨ r = ⊤",1)
    require("n = 2 ∨ r = 1" in dimension.split("axiom every_pair (")[1].split("axiom ")[0],
            "Missing codimension change")
    product=GOALS.replace("p.1⁻¹ * p.2⁻¹","p.2⁻¹ * p.1⁻¹")
    require(product!=GOALS, "Missing word change")
    key_text="Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) "
    require(GOALS.count(key_text)==1 and key_text in GOALS.split('axiom exact_first (')[1].split('axiom ')[0],
            'Missing first nonzero degree')
    step=GOALS.replace(key_text,key_text.replace('max 2','max 1'))
    controls=[('threshold',step,'RegularityProfile.exact_first'),
              ('dimension',dimension,'RegularityProfile.every_pair'),
              ('word',product,'FinitePerfect.factor_line')]
    report['additional_controls'] = {key:target for key,_,target in controls}
    for key, types, _ in controls:
        alt=out/('wrong-'+key)
        alt.mkdir()
        (alt/'CoreGoals.lean').write_text(types)
        alt_env=dict(claim_env, LEAN_PATH=str(alt)+os.pathsep+claim_env['LEAN_PATH'])
        run(key+'-CoreGoals', [compiler,'-DwarningAsError=true','-o','CoreGoals.olean',
            'CoreGoals.lean'],alt_env,cwd=alt)
        run(key+'-export',[export,'CoreGoals','--',*DECLS],alt_env,cwd=alt,
            target=alt/'Challenge.ndjson')
        require(digest(alt/'Challenge.ndjson')!=digest(out/'Challenge.ndjson'),
                key+' did not change')
    save()

    for name in COMPARE:
        base = [check/'bin'/name, '--verified', '--jobs='+str(args.workers), '--compare']
        run(name, [*base, 'Challenge.ndjson', 'Solution.ndjson'], outer,
            messages=['accepted', '--verified', *(s+' justified by the solution' for s in DECLS)])
        run(name+'-negative', [*base, 'negative/Challenge.ndjson', 'Solution.ndjson'], outer,
            expected=1, messages=['RegularityProfile.first_failure',
                                  'has another type', '--verified'])

        run(name+'-wrong-order', [*base,'wrong-order/Challenge.ndjson','Solution.ndjson'],
            outer,expected=1,messages=['RegularityProfile.classification',
                                        'has another type', '--verified'])

        for key, _, decl in controls:
            run(name+'-wrong-'+key, [*base,'wrong-'+key+'/Challenge.ndjson','Solution.ndjson'],
                outer,expected=1,messages=[decl,'has another type','--verified'])

    config = dict(export_file_path='Solution.ndjson', num_threads=args.workers,
                  stack_size_bytes=134217728, permitted_axioms=AXIOMS,
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_declars=DECLS, pp_to_stdout=True, pp_options=dict(proofs=False, width=100),
                  print_success_message=True)
    (out/'nanoda.json').write_text(json.dumps(config, indent=2)+'\n')
    run('nanoda', [check/'bin/nanoda_bin', 'nanoda.json'], outer, messages=['with no errors'])
    for name in ['leanchecker','leanchecker-paranoid']:
        run(name, [check/'bin'/name, '--from-export', 'Solution.ndjson'], outer,
            messages=['kernel accepts the solution'])
    if args.lean4lean:
        exe = args.lean4lean.resolve()
        report['lean4lean_revision_for_reproduction'] = LEAN4LEAN_REV
        report['tools']['lean4lean'] = digest(exe)
        run('lean4lean', [exe,'--fresh','-v','Result.Exact'], build, cwd=objects)
    report['status'] = 'passed'
    save()
    print('PASS',out/'results.json')

if __name__ == '__main__':
    main()
