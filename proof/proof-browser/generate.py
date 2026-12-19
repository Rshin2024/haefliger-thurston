"""Index the HT01 sources using one direct-audit graph and Lean declaration ranges.

Called by build.py. Python 3.9+, standard library only. Run the proof verifier and the proof-term audit separately.
"""
from collections import Counter, deque
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
TARGETS = (
    ("connectivity", "PlainHaefliger.solution", "HTSmooth", "PlainHaefliger.Question", "PlainQuestion"),
    ("extension", "DirectQuestion.extend", "DirectAnswer", "DirectQuestion.Extension", "DirectQuestion"),
)
BRANCHES = (
    ("PlainHaefliger.solution", "Connectivity"),
    ("DirectQuestion.extend", "Extension"),
    ("SmoothTransport.Box.cube", "Spatial cube"),
    ("SmoothTransport.vanishing", "Transport"),
    ("HaefligerThurston.plot_vanishing", "Plot proof"),
    ("HaefligerThurston.Geometric.Front.through_lower", "Lower range"),
    ("HaefligerThurston.Geometric.Above.kill", "Sphere transfer"),
)
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
LEAN = "4.34.0-rc1"
MATHLIB = "274ed6d67d9b226c557813b9ce437574cccdce11"
FILES = 2986
SCOPES = ("connectivity", "extension", "both")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tree(hashes, suffix):
    result = hashlib.sha256()
    for mod in sorted(hashes):
        result.update((mod + suffix).encode() + b"\0" + bytes.fromhex(hashes[mod]))
    return result.hexdigest()


def table(path, required):
    with path.open(encoding="utf-8") as f:
        cols = f.readline().rstrip("\n").split("\t")
        check(set(required.split()).issubset(cols) and len(cols) == len(set(cols)), f"Bad header in {path}")
        for line, row in enumerate(f, start=2):
            fields = row.rstrip("\n").split("\t")
            check(len(cols) == len(fields), f"Malformed {path.name} line {line}")
            yield dict(zip(cols, fields))


def report_checksums(path):
    required = {"summary.json", "sources.tsv", "endpoints.tsv", "modules.tsv",
                "project-declarations.tsv", "graph.tsv.gz", "checkpoints.tsv"}
    seen = set()
    for line in (path / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha, name = line.split("  ", 1)
        if name in required:
            check(name not in seen and digest((path / name).read_bytes()) == sha,
                  f"Duplicate or mismatched report checksum for {name}")
            seen.add(name)
    check(seen == required, "Incomplete direct-audit checksum list")


def load_audit(path, preview):
    expected = [r[1] for r in TARGETS]
    eps = list(table(path / "endpoints.tsv", "node flag root module question questionModule questionNode"))
    check(len(eps) == 2, "Expected exactly two roots")
    for j, row in enumerate(eps):
        check(int(row["node"]) == j and
              tuple(row[k] for k in ("flag", "root", "module", "question", "questionModule")) == TARGETS[j],
              f"Wrong audit root or question at index {j}")
    if preview:
        check((path / "PREFLIGHT.txt").is_file() and not (path / "summary.json").exists(),
              "Preview is only for clearly marked, unreplayed preflight tables")
        return eps, None
    check(not (path / "PREFLIGHT.txt").exists(), "Use completed reports for a release")
    report_checksums(path)
    stats = json.loads((path / "summary.json").read_text(encoding="utf-8"))
    check(stats["status"] == "PASS" and stats["root_order"] == expected and
          stats["reach_flags"] == ["unused", *SCOPES], "Unexpected report or audit status")
    check(stats["lean"] == LEAN and stats["mathlib"] == MATHLIB, "Different Lean or mathlib revision")
    check(stats["replayed_in_empty_kernel_environment"] and stats["kernel_trust_level"] == 0 and
          stats["verified_per_node_reachability"] and stats["independently_restated_types_elaborated"],
          "Missing kernel replay or type checks")
    for j, (flag, name, mod, question, qmod) in enumerate(TARGETS):
        r = stats["roots"][name]
        check((r["node"], r["flag"], r["declared_in"], r["question"], r["question_module"]) ==
              (j, flag, mod, question, qmod), f"Unexpected audited statement for {name}")
        check(sorted(r["axioms"]) == AXIOMS and not r["unsafe"] and not r["partial"] and
              r["named_type_checked_in_kernel"] and r["proof_type_checked_before_and_after_replay"],
              f"Unexpected axioms or checks for {name}")
    return eps, stats


def source_data(args, stats):
    rows = list(table(args.audit / "sources.tsv",
                      "source lines reached connectivity extension shared sourceSHA256 compiledSHA256 imports"))
    modules = sorted(p.stem for p in args.source.glob("*.lean"))
    ids = {mod: i for i, mod in enumerate(modules)}
    checks = {r["source"]: r for r in rows}
    check(len(modules) == FILES and len(rows) == FILES and
          set(checks) == {m+".lean" for m in modules}, "The browser requires the exact HT01 source list")
    files, hashes, objects = [], {}, {}
    mismatches = 0
    for mod in modules:
        name = mod + ".lean"
        row = checks[name]
        p = args.source / name
        check(not p.is_symlink() and re.fullmatch("[A-Za-z][A-Za-z0-9_]*", mod), f"Bad source {p}")
        raw = p.read_bytes()
        hashes[mod] = digest(raw)
        check(hashes[mod] == row["sourceSHA256"], f"Source SHA-256 mismatch for {name}")
        text = raw.decode("utf-8")
        check("\r" not in text and len(text.splitlines()) == int(row["lines"]), f"Lines differ in {name}")
        obj = args.objects / (mod + ".olean")
        objects[mod] = digest(obj.read_bytes())
        mismatches += int(objects[mod] != row["compiledSHA256"])
        imports = row["imports"].split(",") if row["imports"] else []
        check(all(m in ids or m.startswith("Mathlib.") for m in imports), f"Unknown import in {name}")
        files.append([mod, text, hashes[mod], [ids[m] for m in imports if m in ids],
                      [m for m in imports if m not in ids]])
    check(not mismatches or not args.require_matching_objects, f"{mismatches} different compiler objects")
    check(not files[ids["PlainQuestion"]][3] and files[ids["PlainQuestion"]][4],
          "PlainQuestion must have only mathlib imports")
    source_tree = tree(hashes, ".lean")
    count = sum(int(row["lines"]) for row in rows)
    if stats:
        check(stats["project_sources"] == len(modules) and stats["project_lines"] == count and
              stats["project_source_tree_sha256"] == source_tree, "Source totals or tree SHA-256 differ")
        if not mismatches:
            check(stats["project_object_tree_sha256"] == tree(objects, ".olean"), "Object tree mismatch")
    print(f"Matched {len(modules):,} sources, {count:,} lines. Changed range objects: {mismatches}",flush=True)
    return files, ids, checks, count, source_tree, mismatches


def ranges(path, ids, checks, files):
    lines = [f[1].splitlines() for f in files]
    found = {}
    with path.open(encoding="utf-8") as data:
        for line in data:
            if not line.startswith("range\t"):
                continue
            _, mod, name, *raw = line.rstrip("\n").split("\t")
            if mod not in ids:
                continue
            pos, col, stop, col_stop, a, b = map(int, raw)
            if not 0 < pos <= int(checks[mod+".lean"]["lines"]):
                continue
            check(name not in found or found[name][0] == mod, f"Ambiguous compiler range {name}")
            # Some compiler ranges include a trailing line break. Leave empty
            # separators unshaded without changing any selection position.
            src = lines[ids[mod]]
            b = min(b, len(src))
            while b > pos and not src[b-1].strip():
                b -= 1
            found[name] = [mod, pos, [a, b, col, col_stop]]
    check(found, "No local declaration ranges read")
    return found


def graph(path, ids, checks, eps, stats):
    mods = {int(r["id"]): r["module"] for r in table(path / "modules.tsv", "id module")}
    rows = list(table(path / "project-declarations.tsv", "source node name kind reached"))
    rec = {int(r["node"]): r for r in rows}
    check(len(rows) == len(rec) == len(set(x["name"] for x in rows)), "Duplicate declaration")
    counts = Counter()
    for r in rows:
        check(r["reached"] in SCOPES and r["source"] in checks, f"Bad source or scope for {r['name']}")
        counts[r["source"], "reached"] += 1
        for scope in SCOPES[:2]:
            if r["reached"] in ("both", scope):
                counts[r["source"], scope] += 1
        if r["reached"] == "both":
            counts[r["source"], "shared"] += 1
    for name, row in checks.items():
        for k in ("reached", "connectivity", "extension", "shared"):
            check(counts[name, k] == int(row[k]), f"Wrong {k} count for {name}")
    for root in eps:
        proof, goal = rec[int(root["node"])], rec[int(root["questionNode"])]
        check((proof["name"], proof["source"], proof["kind"]) ==
              (root["root"], root["module"]+".lean", "theorem"), "Root does not name a theorem")
        check((goal["name"], goal["source"], goal["kind"], goal["reached"]) ==
              (root["question"], root["questionModule"]+".lean", "definition", root["flag"]),
              f"Unexpected goal {root['question']}")
    names = set()
    references = {}
    imported, ax = 0, []
    with gzip.open(path / "graph.tsv.gz", "rt", encoding="utf-8") as f:
        check(f.readline().strip().split("\t") == [
            "id", "name", "moduleId", "kind", "safety", "typeHash", "valueHash",
            "typeEdges", "valueEdges", "extraEdges"], "Unknown graph format")
        for i, line in enumerate(f):
            fields = line.rstrip("\n").split("\t")
            idx, raw_name, mid, kind, safety, _, _, *groups = fields
            name, mod = json.loads(raw_name), mods[int(mid)]
            check(len(groups) == 3 and int(idx) == i and name not in names, f"Bad graph row {idx}")
            names.add(name)
            if kind == "axiom":
                ax.append(name)
            check((i in rec) == (mod in ids), f"Ownership differs for {name}")
            if i not in rec:
                continue
            r = rec[i]
            check((name, mod+".lean", kind, safety) == (r["name"], r["source"], r["kind"], "safe"),
                  f"Graph metadata differ at {name}")
            edges, outside = {}, set()
            for bit, group in enumerate(groups):
                for ref in group.split(","):
                    if not ref:
                        continue
                    j = int(ref)
                    if j not in rec:
                        outside.add(j)
                    elif j != i:
                        edges[j] = edges.get(j, 0) | (1 << bit)
            references[i] = (edges, len(outside))
            imported = max(imported, max(outside, default=0))
    check(len(references) == len(rec) and imported < len(names), "Missing or out-of-range graph records")
    check(sorted(ax) == AXIOMS, "Unexpected axiom set in graph")
    for row in eps:
        check(references[int(row["node"])][0][int(row["questionNode"])] & 1,
              f"Missing direct type link to {row['question']}")
    if stats:
        check(len(names) == stats["unique_replayed_nodes"] and len(rec) == stats["project_nodes"],
              "Graph counts differ from replay")
    return rec, references, len(names)


def walk(nodes, source, only_value=False):
    parent = [-2] * len(nodes)
    parent[source] = -1
    todo = deque([source])
    while todo:
        i = todo.popleft()
        for e in nodes[i][5]:
            if only_value and not (e & 2):
                continue
            j = e // 8
            if parent[j] == -2:
                parent[j] = i
                todo.append(j)
    return parent


def index(path, ids, loc, rec, edges, stats):
    # Each local edge encodes target * 8 plus three independent reference bits.
    # The UI can expose source-only declarations, but must never invent graph links.
    order = sorted(rec, key=lambda j: rec[j]["name"])
    pos = {j: i for i, j in enumerate(order)}
    nodes = []
    for i in order:
        r = rec[i]
        name, mod = r["name"], r["source"][:-5]
        own, line, span = loc.get(name, [mod, 0, []])
        check(own == mod, f"Range origin differs for {name}")
        refs, others = edges[i]
        nodes.append([name, ids[mod], line, r["kind"], span,
                      sorted(8*pos[target]+tag for target,tag in refs.items()), others])
    count = len(nodes)
    where = {row[0]: i for i, row in enumerate(nodes)}
    for name in sorted(loc):
        if name not in where:
            mod, line, span = loc[name]
            where[name] = len(nodes)
            nodes.append([name, ids[mod], line, "source", span, [], 0])
    roots, bodies = [], []
    for k, (name, title) in enumerate(BRANCHES):
        source = where[name]
        check(source < count, f"Expected graph anchor {name}")
        parent = walk(nodes, source)
        reached = sum(v != -2 for v in parent)
        if k < len(TARGETS):
            flag = TARGETS[k][0]
            for j in order:
                check((parent[pos[j]] != -2) == (rec[j]["reached"] in (flag, "both")),
                      f"Project path mismatch for {name} at {rec[j]['name']}")
            if stats:
                check(reached == stats["roots"][name]["project_nodes"], f"Project count mismatch for {name}")
            bodies.append(walk(nodes, source, only_value=True))
        for node, previous in zip(nodes, parent):
            node.append(previous)
        roots.append([source, title, reached])
    for row in table(path / "checkpoints.tsv", "root flag node name module reached bodyHops"):
        k = SCOPES.index(row["flag"])
        check(k < 2 and row["root"] == TARGETS[k][1], "Unexpected checkpoint root")
        x = where[row["name"]]
        check(x == pos[int(row["node"])] and nodes[x][1] == ids[row["module"]], "Checkpoint origin mismatch")
        depth = 0
        while bodies[k][x] >= 0:
            x = bodies[k][x]
            depth += 1
        check(x == roots[k][0] and depth == int(row["bodyHops"]), f"Body path mismatch for {row['name']}")
    print("Local graph counts:", {title: n for _, title, n in roots}, flush=True)
    return nodes, where, roots, bodies, order


# Each stage links to a real named declaration with a compiler range.
# The reading order is expository. Its order carries no graph semantics.
ROUTE = [
    ["The two endpoints"],
    ["PlainQuestion", "The smooth question", "PlainHaefliger.Question",
     "This file imports only mathlib. For each n ≥ 0 the homotopy fiber of the derivative should be 2n-connected. Degree zero asks for a single path component."],
    ["HTSmooth", "The solution", "PlainHaefliger.solution",
     "The proof transfers connectivity to the stated fiber with no geometric premises. This file also treats all basepoints and round spheres."],
    ["DirectQuestion", "Sphere extension", "DirectQuestion.Extension",
     "For n > 0 and 0 ≤ i ≤ 2n, extend any map from the unit i-sphere into the internal framed space to the closed ball. The boundary values must agree point by point."],
    ["DirectAnswer", "The extension proof", "DirectQuestion.extend",
     "The two proofs share the theorem smooth. In the extension proof, nullhomotopy on a simplex boundary yields an actual map of the round ball."],
    ["DirectSpheres", "From spheres to balls", "HaefligerThurston.Direct.UpTo.fills",
     "Pass from the boundary of a simplex to the round sphere. A free nullhomotopy suffices to fill each prescribed boundary map."],
    ["Comparing the models"],
    ["PlainCompareGerms", "The topology of germs", "PlainHaefliger.arrowHomeo",
     "In both presentations, two maps give the same arrow if they agree near the same source. Compare the quotients of the disjoint unions of chart domains."],
    ["PlainCompareNerves", "Invertible derivatives", "PlainHaefliger.linearLevel",
     "The reverse entry in every composable string is the inverse matrix. This gives a homeomorphism at each level, compatible with the face maps."],
    ["PlainCompareRealize", "Path-space fibers", "PlainHaefliger.fiberHomeo",
     "Glue the level maps on the fat realizations, which identify faces only. Transport paths to the distinguished vertex to obtain a homeomorphism of fibers."],
    ["PlainCompare", "Pointed transfer", "PlainHaefliger.answer",
     "The fiber comparison preserves the chosen point and induces equivalences of homotopy groups. The argument treats codimension zero separately."],
    ["PlainCompareZero", "Codimension zero", "PlainHaefliger.Zero.components",
     "Only degree zero occurs here. Explicit paths connect points of the fiber to the basepoint."],
    ["Starting the induction"],
    ["DirectCore", "Induction on degree", "HaefligerThurston.direct_from_one",
     "Start with path components and loops. At every degree i from 2 to 2n the induction hypothesis supplies all the lower degrees needed by the sphere argument."],
    ["ReadCut", "Finite framed covers", "HaefligerThurston.Geometric.extract",
     "Replace a map from a compact metric space into the homotopy fiber by a homotopic realization of finite cover data."],
    ["LiftFrame", "Recovering frames", "HaefligerThurston.Geometric.can_frame",
     "Use the path of linear data to choose compatible frames on the covering sets."],
    ["FrameDirect", "Below codimension", "HaefligerThurston.Geometric.Front.through_lower",
     "In degrees i < n, contract the sphere using local smooth lifts and a common vertex. In particular, this supplies the loop case when n ≥ 2."],
    ["FastCover", "Local weights", "HaefligerThurston.Geometric.Fast.cover",
     "A colored refinement gives weights with smooth germs near the image of the sphere in an i-dimensional plane."],
    ["Fast", "Rapid expansion", "HaefligerThurston.Geometric.Fast.exists_map",
     "On an i-dimensional plane with i < n, a smooth map can take arbitrarily small values while expanding every tangent vector by a prescribed factor."],
    ["RankOne", "Loops in rank one", "HaefligerThurston.Geometric.rank_one_loop",
     "Codimension one needs a separate calculation of loops. The two derivative signs distinguish the arrow representatives used in the calculation."],
    ["LineArrows", "The two signs", "HaefligerThurston.Geometric.rank_one_arrows",
     "Move the source along a smooth chart and interpolate to the identity. A reflection handles arrows with negative derivative."],
    ["Detecting higher spheres"],
    ["Above", "The higher step", "HaefligerThurston.Geometric.Above.kill",
     "With the lower homotopy groups trivial, reduce the next degree to a filling of integral chains on a spatial cube."],
    ["AboveDetect", "Detection by cycles", "HaefligerThurston.Geometric.Above.detect",
     "Read a cocycle on the faces of a sphere. Its vanishing detects nullhomotopy in the first possible nonzero degree."],
    ["FrameThick", "Thickening a cover", "HaefligerThurston.Geometric.Front.thick_family",
     "Thicken the finite framed sphere data by spatial parameters, preserving the represented homotopy class."],
    ["AboveRead", "Reading small simplices", "HaefligerThurston.Geometric.Above.read_agree",
     "Restrict to small affine simplices and compare their readings in the framed space. This allows local choices to be used in a chain argument."],
    ["AboveEnds", "Comparing endpoints", "HaefligerThurston.Geometric.Above.Transport.invisible",
     "A filling of the cube labels and a path between their readings force the detecting class of the sphere to vanish."],
    ["Spatial cubes"],
    ["BoxCycle", "The 2n bound", "SmoothTransport.Box.cube",
     "With every face fixed, integral fillings reach degree n. Freeing one coordinate at a time raises the bound to 2n for the unmarked cube."],
    ["Fold", "Finding blank levels", "SmoothTransport.Box.fragment",
     "Modify a cycle by a boundary so each term becomes horizontal near some slice in a prescribed open interval. The slice may depend on the term."],
    ["FoldEnd", "The free end", "SmoothTransport.Box.Slab.end_acyclic",
     "For each finite family, compress the slab into a region where all its germs are horizontal. Keep the required faces fixed."],
    ["StripMayer", "Finite unions", "HaefligerThurston.Strip.Part.mayer",
     "Mayer–Vietoris for a finite union needs acyclicity through N on single pieces and through N − 1 on multiple intersections."],
    ["StripProduct", "Products of strips", "HaefligerThurston.Strip.Acyclic.prod",
     "After cutting at common blank levels, combine the filling results for the resulting independent factors."],
    ["BoxCompact", "Fixed boundaries", "SmoothTransport.Box.Window.acyclic",
     "A chart identifies Euclidean space with the interior of the box. Pull back to compactly supported transport, fill there and return to the marked box."],
    ["Transport and smooth plots"],
    ["PlaqueGlobal", "Global transport", "SmoothTransport.Plaque.global_transport",
     "Assemble local plaque transport into a global family indexed by two simplex points, with a single compact support bound."],
    ["PlaqueDyadic", "Dyadic composition", "SmoothTransport.Plaque.Triangle.double",
     "Compose along midpoints and propagate the local triangle identity to a larger scale."],
    ["TransportHomology", "Integral vanishing", "SmoothTransport.vanishing",
     "Transport and normalized smooth plots are isomorphic as simplicial sets. This carries vanishing in degrees 1 through n to two-endpoint transport."],
    ["SmoothPlotVanishing", "Plot homology", "HaefligerThurston.plot_vanishing",
     "Here the calculation is expressed in mathlib’s integral simplicial homology, in all spatial dimensions n and degrees 0 < k ≤ n."],
    ["AffinePlotModel", "Based plots", "HaefligerThurston.AffinePlot.Plot",
     "Normalize a family of compactly supported diffeomorphisms by multiplying on the right by the inverse of its value at the last vertex."],
    ["CompactGroup", "Smooth maps", "HaefligerThurston.Rapid.group",
     "Each permutation and its inverse are smooth. Every point outside some ball is fixed."],
    ["Filling construction"],
    ["FinishInduction", "Joint induction", "HaefligerThurston.Finish.through",
     "The proof treats ordinary cycles and controlled families together. The induction combines the ordinary step with a comparison on a cofinite tail."],
    ["FinishOrdinary", "Ordinary cycles", "HaefligerThurston.Finish.ordinary_step",
     "A linear isomorphism carries the argument in Euclidean coordinates to every real normed space of the required finite dimension."],
    ["FinishThin", "Families on a tail", "HaefligerThurston.Finish.thin",
     "A simultaneous argument recovers the family on a cofinite tail. The ordinary case handles the remaining finitely many indices."],
    ["HigherRealWeighted", "Weighted chains", "HaefligerThurston.WeightedCE.scalar_contraction",
     "Combine local scalar calculations by induction on the support to obtain uniform control on weighted Lie algebra chains."],
    ["FourierGaugeDiagram", "The smooth tower", "HaefligerThurston.Fourier.Gauge.verify",
     "Verify smooth torus data and derivative bounds for the rows, arrows, cycles and connecting chains of the tower."],
    ["AdjustOrdinary", "Sheet corrections", "HaefligerThurston.Sheets.Adjust.ordinary",
     "Prepare ordinary cycles for the cut construction and carry out the degree-one correction."],
    ["DevelopmentSquare", "The square identity", "HaefligerThurston.Paths.Batch.Scale.total_square",
     "Move the actions to a common chart to show that two successive applications of the total differential give zero."],
    ["ReceiptValue", "Choice of direction", "HaefligerThurston.Receipt.independent",
     "Compare two permitted directions using common representatives. The induced values on compact relative classes agree."],
    ["ValueRoot", "Recovery at the root", "HaefligerThurston.Paths.Batch.Scale.root_zero",
     "Reassemble the initial cut patterns and evaluate the recovered class using a map that kills the edge relations."],
]


# Extra waypoints, some of them corollaries outside the two dependency closures.
LINKS = {
    "PlainQuestion": [
        ("Germs", "PlainHaefliger.Arrow"), ("Faces", "PlainHaefliger.Face"),
        ("Fiber", "PlainHaefliger.Framed"), ("Question", "PlainHaefliger.Question"),
        ("See solution →", "PlainHaefliger.solution"),
    ],
    "HTSmooth": [
        ("Statement", "PlainHaefliger.Question"), ("All points", "PlainHaefliger.any_point"),
        ("Round balls", "PlainHaefliger.round_extension"), ("S⁴", "PlainHaefliger.sphere_four"),
    ],
    "DirectQuestion": [
        ("Four-sphere", "DirectQuestion.Four"), ("See proof →", "DirectQuestion.extend"),
    ],
    "DirectAnswer": [
        ("Smooth theorem", "HaefligerThurston.smooth"), ("All points", "HaefligerThurston.all_frames"),
        ("Extend", "DirectQuestion.extend"),
    ],
    "PlainCompareRealize": [
        ("Continuity", "PlainHaefliger.normal_continuous"), ("Basepoint", "PlainHaefliger.fiber_basepoint"),
    ],
    "PlainCompare": [
        ("Equivalence", "PlainHaefliger.homotopyEquiv"), ("Both directions", "PlainHaefliger.question_iff"),
    ],
    "DirectCore": [
        ("Inductive step", "HaefligerThurston.step_direct"),
        ("Codimension ≥ 2", "HaefligerThurston.direct_above_one"),
    ],
    "TransportHomology": [
        ("Plot isomorphism", "SmoothTransport.plotIso"), ("Finite filling", "SmoothTransport.exactness"),
    ],
    "FinishInduction": [
        ("Ordinary step", "HaefligerThurston.Finish.ordinary_step"), ("Tail step", "HaefligerThurston.Finish.tail_step"),
    ],
}


def build(args):
    eps, stats = load_audit(args.audit, args.preview)
    files, ids, checks, lines, source_tree, mismatches = source_data(args, stats)
    loc = ranges(args.ranges, ids, checks, files)
    rec, edges, total = graph(args.audit, ids, checks, eps, stats)
    nodes, where, roots, bodies, order = index(args.audit, ids, loc, rec, edges, stats)
    stages = [r for r in ROUTE if len(r) > 1]
    check(len({s[0] for s in stages}) == len(stages), "Duplicate reading module")
    check(set(LINKS) <= {s[0] for s in stages}, "Extra links at unknown stage")
    for mod, _, name, _ in stages:
        check(name in where and nodes[where[name]][1] == ids[mod] and
              where[name] < len(order) and nodes[where[name]][2], f"Missing reading path anchor {name}")
        for _, target in LINKS.get(mod, []):
            check(target in loc, f"Missing waypoint {target}")
    summary = dict(roots=roots, graph_size=total, preview=args.preview,
                   lines=lines, located=sum(bool(x[2]) for x in nodes[:len(order)]),
                   lean=LEAN, mathlib=MATHLIB, source_tree=source_tree, mismatches=mismatches,
                   project_nodes=len(order), proof_files=len({x["source"] for x in rec.values()}),
                   replay_counts=[stats["roots"][t[1]]["reachable"] for t in TARGETS] if stats else [])
    payload = dict(files=files, nodes=nodes, summary=summary, route=ROUTE,
                   bodies=bodies, order=order, shortcuts=LINKS)
    html = (HERE / "reader.html").read_text(encoding="utf-8")
    for token, filename in [("/*__style__*/", "guide.css"), ("/*__code__*/", "reader.js")]:
        check(html.count(token) == 1, f"Missing or duplicate token {token}")
        html = html.replace(token, (HERE / filename).read_text(encoding="utf-8"))
    check(html.count("@@RECORDS@@") == 1, "Missing or duplicate data placeholder")
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    data = data.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
    raw = html.replace("@@RECORDS@@", data).encode("utf-8")
    with args.out.open("xb") as f:
        f.write(raw)
    print(f"{len(stages)} reading stops, {len(loc):,} compiler ranges, {total:,} graph nodes")
    print("Source tree SHA-256", source_tree)
    print(f"{args.out} · {len(raw):,} bytes · SHA-256 {digest(raw)}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ["source", "out", "ranges", "audit", "objects"]:
        p.add_argument(name, type=Path)
    p.add_argument("--preview", action="store_true")
    p.add_argument("--require-matching-objects", action="store_true")
    build(p.parse_args())
