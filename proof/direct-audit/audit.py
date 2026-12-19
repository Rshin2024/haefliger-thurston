#!/usr/bin/env python3
"""Verify the two selected proof terms in an existing, version-pinned Lean build.

This tool reads Lean and project artifacts. Report files are written only
under a new output directory. For provenance, use a clean source build.
No packages are installed or downloaded. Requires Python 3.9+.
"""
import argparse
from array import array
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN_VERSION = "4.34.0-rc1"
MATHLIB = "274ed6d67d9b226c557813b9ce437574cccdce11"
CLAIMS = (
    ("PlainHaefliger.solution", "HTSmooth"),
    ("DirectQuestion.extend", "DirectAnswer"),
)
QUESTIONS = (
    ("PlainHaefliger.Question", "PlainQuestion"),
    ("DirectQuestion.Extension", "DirectQuestion"),
)
# Exact declaration / module pairs expected in the two independent term walks.
BOTH = (
    ("HaefligerThurston.smooth", "DirectAnswer"),
    ("HaefligerThurston.direct_from_one", "DirectCore"),
    ("HaefligerThurston.step_direct", "DirectCore"),
    ("HaefligerThurston.Geometric.Front.through_lower", "FrameDirect"),
    ("HaefligerThurston.Geometric.Front.thick_family", "FrameThick"),
    ("HaefligerThurston.Geometric.extract", "ReadCut"),
    ("HaefligerThurston.Geometric.can_frame", "LiftFrame"),
    ("HaefligerThurston.Geometric.rank_one_loop", "RankOne"),
    ("HaefligerThurston.Geometric.rank_one_arrows", "LineArrows"),
    ("HaefligerThurston.Geometric.Above.kill", "Above"),
    ("SmoothTransport.Box.cube", "BoxCycle"),
    ("SmoothTransport.Box.fragment", "Fold"),
    ("HaefligerThurston.Strip.Part.mayer", "StripMayer"),
    ("HaefligerThurston.Strip.Acyclic.prod", "StripProduct"),
    ("SmoothTransport.vanishing", "TransportHomology"),
    ("HaefligerThurston.Finish.through", "FinishInduction"),
    ("HaefligerThurston.Finish.ordinary_step", "FinishOrdinary"),
    ("HaefligerThurston.Finish.tail_step", "FinishInduction"),
)
CHECKPOINTS = (
    (
        ("PlainHaefliger.answer", "PlainCompare"),
        ("PlainHaefliger.homotopyEquiv", "PlainCompare"),
        ("PlainHaefliger.fiberHomeo", "PlainCompareRealize"),
        ("PlainHaefliger.fiber_basepoint", "PlainCompareRealize"),
        ("PlainHaefliger.Zero.components", "PlainCompareZero"),
    ),
    (
        ("HaefligerThurston.Direct.rim_null", "DirectSpheres"),
        ("HaefligerThurston.Direct.UpTo.fills", "DirectSpheres"),
        ("HaefligerThurston.Geometric.ball_extension", "GermBall"),
    ),
)
TYPE_TESTS = (
    ("connectivityTarget", ("connectivityPositiveRank", "connectivityPositiveDegree",
                            "connectivityOpenEndpoint", "connectivityUnframed",
                            "connectivityConstantNormal")),
    ("extensionTarget", ("extensionAllRanks", "extensionPositiveDegree", "extensionOpenEndpoint",
                         "extensionWrongDimension", "extensionIgnoreBoundary", "extensionUnframed")),
)
AUDITOR_FILES = ("Walk.lean", "Compare.lean", "Types.lean", "audit.py")
ALLOWED = {
    "propext": "Init.Core", "Classical.choice": "Init.Prelude", "Quot.sound": "Init.Core"
}
QUOTIENTS = {"Quot", "Quot.ind", "Quot.lift", "Quot.mk"}
NEGATIVE = {"sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat", "lcProof"}
SCOPE = ("unused", "connectivity", "extension", "both")
KINDS = {"constructor", "inductive", "recursor", "definition", "theorem", "opaque",
         "axiom", "quotient"}


def require(ok, text):
    if not ok:
        raise ValueError(text)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def fields(path, header):
    with path.open(encoding="utf-8") as src:
        require(src.readline().rstrip("\n").split("\t") == header, f"Bad header in {path}")
        for line_no, line in enumerate(src, 2):
            parts = line.rstrip("\n").split("\t")
            require(len(parts) == len(header), f"Malformed row {line_no} in {path}")
            yield parts


def row(out, *v):
    items = list(map(str, v))
    require(all('\t' not in s and '\n' not in s and '\r' not in s for s in items),
            "Unescaped control character in report")
    print(*items, file=out, sep="\t")


def local_sources(root, objects, build_sources=None):
    """Flat, single-module import convention of the proof package."""
    files = {}
    todo = [c[1] for c in CLAIMS]
    while todo:
        name = todo.pop()
        if name in files:
            continue
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), f"Unexpected local module {name}")
        src, obj = root / (name + ".lean"), objects / (name + ".olean")
        for path in (src, obj):
            require(path.is_file() and not path.is_symlink(), f"Missing file or symlink: {path}")
        text = src.read_text(encoding="utf-8")
        # The lexical checks supplement the kernel walk. They do not
        # replace parsing or certify correspondence with compiled objects.
        require(not re.search(r"[\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]", text),
                f"Suspicious direction/invisible controls in {src}")
        flat = re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", text), flags=re.S)
        bad = re.search(r"\b(?:sorry|sorryAx|axiom|admit|unsafe|native_decide|implemented_by|"
                        r"extern|ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd|"
                        r"elab_rules|initialize|mkSorry|unsafeCast|addDecl)\b", flat)
        require(not bad, f"Source warning in {src}: {bad[0] if bad else ''}")
        imports = []
        for line in flat.splitlines():
            if not re.match(r"^\s*(?:public\s+)?import\s", line):
                continue
            m = re.fullmatch(r"\s*(?:public\s+)?import\s+([\w.]+)\s*", line)
            require(m, f"Unsupported import in {src}: {line}")
            imports.append(m[1])
            if not m[1].startswith("Mathlib."):
                todo.append(m[1])
        # An explicitly supplied build-source tree is allowed solely for a copied
        # release. Source identities and source scans always use the release.
        reference = src
        source_hash = digest(src)
        if build_sources is not None:
            reference = build_sources / src.name
            require(reference.is_file() and not reference.is_symlink() and
                    digest(reference) == source_hash,
                    f"Build sources differ from the release: {name}")
        files[name] = (source_hash, digest(obj), tuple(imports), len(text.splitlines()),
                       reference.stat().st_mtime_ns > obj.stat().st_mtime_ns)
    return files


def hash_tree(files, index):
    h = hashlib.sha256()
    ext = ".lean" if index == 0 else ".olean"
    for name in sorted(files):
        h.update((name + ext).encode() + b"\0" + bytes.fromhex(files[name][index]))
    return h.hexdigest()


def compare_sources(root, mirror, files):
    """Check every source byte in the root-reachable import graph against a second tree."""
    if mirror is None:
        return
    for name in sorted(files):
        path = mirror / (name + ".lean")
        require(path.is_file() and not path.is_symlink(), f"Missing mirror file or symlink: {path}")
        require(path.read_bytes() == (root / path.name).read_bytes(),
                f"Source bytes disagree for {name}")


def auditor_hashes():
    return {p: digest(HERE / p) for p in AUDITOR_FILES}


def modules(work, objects, files, libs):
    names, imported, seen = [], [], set()
    for idx, name, path, count, dependencies in fields(
            work / "imports.tsv", ["id", "module", "olean", "declarations", "importedNames"]):
        name, path, dependencies = json.loads(name), json.loads(path), json.loads(dependencies)
        require(int(idx) == len(names) and name not in seen, f"Duplicate or missing module: {name}")
        actual = (objects / path).resolve()
        if name in files:
            require(actual == objects / (name + ".olean"), f"Shadowed project object: {name}")
            require(files[name][2] == tuple(dep for dep in dependencies if dep != "Init"), f"Import mismatch: {name}")
        else:
            relative = Path(*name.split(".")).with_suffix(".olean")
            require(any(actual == (lib / relative).resolve() for lib in libs),
                    f"Unexpected library path: {name} at {actual}")
            if name.split(".")[0] in {"Init", "Lean", "Std"}:
                require(actual == (libs[0] / relative).resolve(), f"Shadowed sysroot object: {name}")
        names.append(name)
        seen.add(name)
        imported.append(int(count))
    require(files.keys() <= seen, "One or more local source modules missing from imports")
    return names, imported


class Graph:
    """Compressed adjacency and unique symbol names. Rows are never eval'd."""

    def __init__(self, work, modules):
        self.modules = modules
        self.names, self.owners, self.kinds, self.lookup = [], [], [], {}
        self.offsets, self.targets, self.link_kinds = [0], array("I"), bytearray()
        self.axioms, self.quot, self.opaque = set(), set(), set()
        header = ["id", "name", "moduleId", "kind", "safety", "typeHash", "valueHash",
                  "typeEdges", "valueEdges", "extraEdges"]
        for parts in fields(work / "graph.tsv", header):
            idx, name, mi, kind, safety, _, value_hash, *links = parts
            idx, name, mi = int(idx), json.loads(name), int(mi)
            require(idx == len(self.names) and name not in self.lookup, f"Duplicate node: {name}")
            require(0 <= mi < len(modules), f"Missing origin for {name}")
            module = modules[mi]
            require(kind in KINDS and safety == "safe", f"Unapproved declaration kind: {name}")
            require((kind in {"theorem", "definition", "opaque"}) == (value_hash != "-"),
                    f"Missing or unexpected body for {name}")
            require(name not in NEGATIVE, f"Prohibited node: {name}")
            if kind == "axiom":
                require(ALLOWED.get(name) == module, f"Unapproved axiom: {name}")
                self.axioms.add(name)
            if kind == "quotient":
                require(name in QUOTIENTS and module == "Init.Prelude",
                        f"Unexpected quotient primitive: {name}")
                self.quot.add(name)
            if kind == "opaque":
                self.opaque.add(name)
            self.lookup[name] = idx
            self.names.append(name)
            self.owners.append(mi)
            self.kinds.append(kind)
            for tag, text in enumerate(links):
                if text:
                    refs = list(map(int, text.split(",")))
                    require(len(set(refs)) == len(refs), f"Duplicate reference in {name}")
                    self.targets.extend(refs)
                    self.link_kinds.extend(bytes([tag]) * len(refs))
            self.offsets.append(len(self.targets))
        require(not self.targets or max(self.targets) < len(self.names), "Dangling kernel edge")
        require(self.axioms == set(ALLOWED), "Review needed, expected the three standard axioms")
        require(self.quot == QUOTIENTS, "Unexpected quotient primitive inventory")
        for i, (claim, module) in enumerate(CLAIMS):
            require(self.names[i] == claim and modules[self.owners[i]] == module and
                    self.kinds[i] == "theorem", f"Invalid claim root: {claim}")
        self.scope = bytearray(len(self.names))
        self.paths = [self.walk(i) for i in range(2)]
        require(0 not in self.scope, "Graph includes unreachable rows")
        self.check_origins(work)
        self.check_scopes(work)

    def check_scopes(self, work):
        """Compare individual flags with the Lean walk, not just the two totals."""
        seen = bytearray(len(self.names))
        for raw_name, bits in fields(work / "reach.tsv", ["name", "mask"]):
            name = json.loads(raw_name)
            require(name in self.lookup, f"Unknown node in the Lean reachability result: {name}")
            idx = self.lookup[name]
            require(not seen[idx] and int(bits) == self.scope[idx],
                    f"Repeated or inconsistent reachability for {name}")
            seen[idx] = 1
        require(0 not in seen, "Missing Lean reachability record")
        for i, (question, module) in enumerate(QUESTIONS):
            require(question in self.lookup, f"Missing expected proposition {question}")
            idx = self.lookup[question]
            require(self.kinds[idx] == "definition" and self.modules[self.owners[idx]] == module,
                    f"Wrong question origin or kind for {question}")
            require(self.scope[i] == 1 << i and self.scope[idx] == 1 << i,
                    f"Endpoint or question reaches the other branch for {question}")
            require(self.offsets[i] < self.offsets[i+1] and
                    self.link_kinds[self.offsets[i]] == 0 and
                    self.targets[self.offsets[i]] == idx,
                    f"Root {CLAIMS[i][0]} has no immediate type edge to {question}")

    def walk(self, root, value_only=False):
        q = deque([root])
        prev = array("i", [-1]) * len(self.names)
        prev[root] = -2
        while q:
            i = q.popleft()
            if not value_only:
                self.scope[i] |= 1 << root
            for edge in range(self.offsets[i], self.offsets[i+1]):
                if value_only and self.link_kinds[edge] != 1:
                    continue
                j = self.targets[edge]
                if prev[j] == -1:
                    prev[j] = edge
                    q.append(j)
        if not value_only:
            for ax in self.axioms:
                require(prev[self.lookup[ax]] != -1, f"Unexpected axiom inventory for {CLAIMS[root][0]}")
        return prev

    def check_origins(self, work):
        self.duplicates = defaultdict(list)
        found = bytearray(len(self.names))
        for mid, name, same in fields(work / "owners.tsv", ["moduleId", "name", "match"]):
            mid, name = int(mid), json.loads(name)
            require(0 <= mid < len(self.modules), "Invalid owner")
            require(same == "true", f"Imported modules disagree on selected declaration {name}")
            idx = self.lookup[name]
            if mid == self.owners[idx]:
                require(not found[idx], f"Duplicate primary origin: {name}")
                found[idx] = 1
            else:
                self.duplicates[idx].append(mid)
        require(0 not in found, "Missing primary origin in raw module data")

    def path(self, root, goal, prev=None):
        from bisect import bisect_right
        idx = self.lookup[goal]
        parts = [goal]
        while idx != root:
            edge = (prev if prev is not None else self.paths[root])[idx]
            require(edge >= 0, f"No route to {goal}")
            idx = bisect_right(self.offsets, edge) - 1
            tag = ("type", "value", "structural")[self.link_kinds[edge]]
            parts.append(f"{self.names[idx]} --{tag}-->")
        return " ".join(reversed(parts))

    def checkpoint_paths(self, out):
        """Require named owners and paths through stored bodies to every proof checkpoint."""
        summary = {}
        with (out / "paths.txt").open("w", encoding="utf-8") as f, \
                (out / "checkpoints.tsv").open("w", encoding="utf-8") as table:
            row(table, "root", "flag", "node", "name", "module", "reached", "bodyHops")
            for root, (claim, _) in enumerate(CLAIMS):
                print(f"From {claim}", file=f)
                print(self.path(root, QUESTIONS[root][0]), file=f)
                values = self.walk(root, value_only=True)
                records = {}
                for goal, expected in BOTH + CHECKPOINTS[root]:
                    require(goal in self.lookup, f"Missing proof checkpoint {goal}")
                    idx = self.lookup[goal]
                    owner = self.modules[self.owners[idx]]
                    require(owner == expected, f"Checkpoint {goal} came from {owner}, expected {expected}")
                    require(self.scope[idx] == (3 if (goal, expected) in BOTH else 1 << root),
                            f"Wrong branch membership for {goal}")
                    require(values[idx] >= 0, f"No body path from {claim} to {goal}")
                    path = self.path(root, goal, values)
                    count = path.count(" --value-->")
                    row(table, claim, SCOPE[root+1], idx, goal, owner, SCOPE[self.scope[idx]], count)
                    records[goal] = {"module": owner, "node": idx, "body_hops": count}
                    print(path, file=f)
                for ax in sorted(self.axioms):
                    print(self.path(root, ax), file=f)
                print(file=f)
                summary[claim] = records
        return summary


def inventory(work, out, graph, files):
    counts, local = Counter(), Counter()
    observed, missed_negative = set(), set(NEGATIVE)
    with (out / "inventory.tsv").open("w", encoding="utf-8") as dest:
        row(dest, "module", "name", "kind", "safety", "reached")
        for mid, name, kind, safety in fields(
                work / "inventory.tsv", ["moduleId", "name", "kind", "safety"]):
            name, module = json.loads(name), graph.modules[int(mid)]
            scope = graph.scope[graph.lookup[name]] if name in graph.lookup else 0
            category = safety if safety != "safe" else kind
            counts[category] += 1
            if module in files:
                local[category] += 1
                # The compiler emits recursive helpers for ordinary definitions.
                require(safety == "partial" and kind == "definition" and
                        name.endswith("._unsafe_rec") and not scope,
                        f"Unexpected local inventory record: {module}/{name}")
            if name in NEGATIVE:
                missed_negative.discard(name)
                require(not scope, f"Forbidden control declaration reachable: {name}")
            if scope:
                require(safety == "safe" and kind in {"axiom", "quotient", "opaque"},
                        f"Invalid reached inventory record: {name}")
                observed.add(name)
            row(dest, module, name, kind, safety, SCOPE[scope])
    require(not missed_negative, "Missing a negative-control declaration")
    require(observed == graph.axioms | graph.quot | graph.opaque, "Incomplete import inventory")
    return counts, local



def compare_newer(run, work, result, root, objects, files, stale):
    """Compare all declaration data if local source has a later timestamp."""
    with (result / "rechecked.tsv").open("w", encoding="utf-8") as f:
        row(f, "module", "records", "different", "binaryEqual", "rebuiltSHA256")
        if not stale:
            return 0
        new = work / "rechecked"
        new.mkdir()
        for mod in sorted(stale):
            run(f"Re-elaborating {mod}",
                ["-o", new / (mod + ".olean"), root / (mod + ".lean")], cwd=root)
        log = run("Comparing all kernel declaration records in those modules",
                  ["--run", HERE / "Compare.lean", objects, new, *sorted(stale)])
        lines = [s.split("\t") for s in log.splitlines() if s.strip()]
        require(len(lines) == len(stale), "New, missing or changed declarations")
        count = 0
        for mod, parts in zip(sorted(stale), lines):
            require(len(parts) == 5 and parts[:2] == ["CHECK", mod] and
                    parts[2] == parts[3] and parts[4] == "0", f"Declaration mismatch in {mod}")
            sha = digest(new / (mod + ".olean"))
            row(f, mod, parts[2], parts[4], int(files[mod][1] == sha), sha)
            count += int(parts[2])
        return count


def check_type_controls(log):
    for r, (claim, _) in enumerate(CLAIMS):
        positive, negatives = TYPE_TESTS[r]
        for tag in ("imported", f"replayed-{r}"):
            for expected in [f"{tag}: type matches EndpointTypes.{positive}",
                             f"{tag}: extra premise rejected: {claim}",
                             f"{tag}: checked proof and statement of {claim}",
                             *(f"{tag}: wrong type rejected: EndpointTypes.{n}" for n in negatives)]:
                require(log.splitlines().count(expected) == 1, f"Missing or repeated test: {expected}")


def report(work, out, graph, files, imported, rechecked, audit_inputs, args):
    """Only the compact portable report is retained. Absolute paths stay temporary."""
    rows = defaultdict(Counter)
    by_root = [Counter(), Counter()]
    local_counts = [Counter(), Counter()]
    for i, (name, kind, mid) in enumerate(zip(graph.names, graph.kinds, graph.owners)):
        module, bits = graph.modules[mid], graph.scope[i]
        rows[module][kind] += 1
        rows[module]["seen"] += 1
        if bits == 3:
            rows[module]["shared"] += 1
        for r in (0, 1):
            if bits & (1 << r):
                rows[module][r] += 1
                by_root[r][kind] += 1
                if module in files:
                    local_counts[r][kind] += 1
    with (out / "modules.tsv").open("w", encoding="utf-8") as table:
        row(table, "id", "module", "origin", "allRecords", "reached", *SCOPE[1:3],
            "shared", *sorted(KINDS))
        for mid, module in enumerate(graph.modules):
            c = rows[module]
            origin = "project" if module in files else module.split(".")[0]
            row(table, mid, module, origin, imported[mid], c["seen"], c[0], c[1],
                c["shared"], *(c[k] for k in sorted(KINDS)))
    with (out / "sources.tsv").open("w", encoding="utf-8") as table:
        row(table, "source", "lines", "reached", *SCOPE[1:3], "shared", "sourceNewer",
            "sourceSHA256", "compiledSHA256", "imports")
        for name in sorted(files):
            s, b, deps, lines, newer = files[name]
            c = rows[name]
            row(table, name + ".lean", lines, c["seen"], c[0], c[1], c["shared"],
                int(newer), s, b, ",".join(sorted(deps)))
    with (out / "identical-copies.tsv").open("w", encoding="utf-8") as table:
        row(table, "declaration", "reportedOrigin", "otherModule")
        for idx in sorted(graph.duplicates):
            for other in graph.duplicates[idx]:
                row(table, graph.names[idx], graph.modules[graph.owners[idx]], graph.modules[other])
    with (out / "project-declarations.tsv").open("w", encoding="utf-8") as table:
        row(table, "source", "node", "name", "kind", "reached")
        for idx in sorted(range(len(graph.names)),
                          key=lambda i: (graph.modules[graph.owners[i]], graph.names[i])):
            mod = graph.modules[graph.owners[idx]]
            if mod in files:
                row(table, mod + ".lean", idx, graph.names[idx], graph.kinds[idx],
                    SCOPE[graph.scope[idx]])
    with gzip.GzipFile(filename=str(out / "graph.tsv.gz"), mode="wb", mtime=0) as gz:
        with (work / "graph.tsv").open("rb") as raw:
            for buf in iter(lambda: raw.read(1024 * 1024), b""):
                gz.write(buf)
    # One portable primary owner per node, including library records. Conflicting
    # duplicates have already been rejected, identical ones are listed separately.
    with gzip.GzipFile(filename=str(out / "owners.tsv.gz"), mode="wb", mtime=0) as gz:
        with io.TextIOWrapper(gz, encoding="utf-8", newline="\n") as table:
            row(table, "node", "moduleId", "module", "name", "kind", "safety", "reached")
            for node, name in enumerate(graph.names):
                mid = graph.owners[node]
                row(table, node, mid, graph.modules[mid], name, graph.kinds[node], "safe",
                    SCOPE[graph.scope[node]])
    with (out / "endpoints.tsv").open("w", encoding="utf-8") as table:
        row(table, "node", "flag", "root", "module", "question", "questionModule", "questionNode")
        for node, (name, module) in enumerate(CLAIMS):
            q, owner = QUESTIONS[node]
            row(table, node, SCOPE[node + 1], name, module, q, owner, graph.lookup[q])
    checkpoints = graph.checkpoint_paths(out)
    inv, local_inv = inventory(work, out, graph, files)
    for stage in ("imported", "replayed"):
        fn = f"proof-types-{stage}.txt"
        src = (work / fn).read_text(encoding="utf-8")
        require(all(c in src for c, _ in CLAIMS), f"Missing {stage} kernel type record")
        (out / fn).write_text(src, encoding="utf-8")
    require(digest(out / "proof-types-imported.txt") == digest(out / "proof-types-replayed.txt"),
            "Declared or inferred type printout changed across replay")
    require(audit_inputs == auditor_hashes(), "Audit scripts changed during the run")
    edges = Counter(graph.link_kinds)
    summary = {
        "status": "PASS",
        "body_path_checkpoints": checkpoints,
        "lean": LEAN_VERSION, "mathlib": MATHLIB,
        "auditor_files_sha256": audit_inputs,
        "root_order": [c[0] for c in CLAIMS],
        "reach_flags": list(SCOPE),
        "verified_per_node_reachability": True,
        "strict_mtime": args.strict_mtime,
        "build_source_timestamp_copy": args.build_source is not None,
        "template_checks_at_import_and_replay": True,
        "typed_controls_per_phase": sum(1+len(wrong) for _,wrong in TYPE_TESTS),
        "type_controls_by_root": {
            claim[0]: {"expected": "EndpointTypes." + positive,
                       "rejected": ["EndpointTypes." + item for item in wrong],
                       "extra_premise_rejected": "False"}
            for claim, (positive, wrong) in zip(CLAIMS, TYPE_TESTS)
        },
        "byte_comparison_with_mirror": args.mirror_source is not None,
        "project_source_tree_sha256": hash_tree(files, 0),
        "project_object_tree_sha256": hash_tree(files, 1),
        "project_sources": len(files), "project_lines": sum(r[3] for r in files.values()),
        "sources_newer_than_object": sorted(n for n in files if files[n][4]),
        "imports": len(graph.modules), "imported_records": sum(imported),
        "import_inventory_by_kind": dict(inv), "project_inventory_by_kind": dict(local_inv),
        "roots": {
            name: {
                "declared_in": src, "reachable": sum(by_root[r].values()),
                "node": r, "flag": SCOPE[r + 1], "question": QUESTIONS[r][0],
                "question_module": QUESTIONS[r][1], "named_type_checked_in_kernel": True,
                "reachable_by_kind": dict(by_root[r]), "project_nodes": sum(local_counts[r].values()),
                "project_by_kind": dict(local_counts[r]),
                "project_modules": sum(rows[m][r] > 0 for m in files),
                "all_modules": sum(rows[m][r] > 0 for m in graph.modules),
                "axioms": sorted(graph.axioms),
                "quotient_primitives": sorted(n for n in graph.quot
                                               if graph.scope[graph.lookup[n]] & (1 << r)),
                "unsafe": 0, "partial": 0, "proof_type_checked_before_and_after_replay": True
            } for r, (name, src) in enumerate(CLAIMS)
        },
        "unique_replayed_nodes": len(graph.names),
        "union_by_kind": dict(Counter(graph.kinds)),
        "project_nodes": sum(rows[m]["seen"] for m in files),
        "project_modules_reached": sum(rows[m]["seen"] > 0 for m in files),
        "shared_nodes": graph.scope.count(3),
        "edges": dict(zip(("type", "value", "structural"), (edges[0], edges[1], edges[2]))),
        "declarations_with_multiple_identical_records": len(graph.duplicates),
        "negative_controls_rejected": sorted(NEGATIVE),
        "replayed_in_empty_kernel_environment": True,
        "kernel_trust_level": 0,
        "independently_restated_types_elaborated": True,
        "full_source_rebuild_performed_by_this_tool": False,
        "identical_records_in_re_elaborated_modules": rechecked,
        "separate_replay_without_other_root": True,
        "independent_fresh_environment_per_root": True,
        "rechecked_records_including_both_copies": sum(sum(a.values()) for a in by_root)
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary


def parse_args():
    ap = argparse.ArgumentParser(description=__doc__)
    default = HERE.parent
    ap.add_argument("--source", type=Path, default=default,
                    help="flat directory of project .lean files")
    ap.add_argument("--objects", type=Path,
                    help="directory of the corresponding .olean files (default --source)")
    ap.add_argument("--out", type=Path, required=True, help="new report directory")
    ap.add_argument("--mathlib", type=Path, default=default / ".lake/packages/mathlib",
                    help="existing, checked-out mathlib with populated .lake builds")
    ap.add_argument("--sysroot", type=Path,
                    default=Path.home() / f".elan/toolchains/leanprover--lean4---v{LEAN_VERSION}",
                    help="absolute path to the pinned Lean installation")
    ap.add_argument("--driver", type=Path,
                    help="optional local driver wrapping that Lean binary")
    ap.add_argument("--strict-mtime", action="store_true",
                    help="also reject project sources newer than their compiled artifacts")
    ap.add_argument("--build-source", type=Path,
                    help="use modification times from a byte-identical build copy (trial mode)")
    ap.add_argument("--mirror-source", type=Path,
                    help="compare source bytes with this optional second flat source tree")
    ap.add_argument("--expect-sources", help="expected project_source_tree_sha256")
    return ap.parse_args()


def main():
    args = parse_args()
    audit_inputs = auditor_hashes()
    root = args.source.resolve()
    build_sources = args.build_source.resolve() if args.build_source else None
    require(not (args.strict_mtime and build_sources),
            "Strict mode always checks the specified release-source timestamps.")
    mirror = args.mirror_source.resolve() if args.mirror_source else None
    objects = (args.objects or root).resolve()
    out, ml, sysroot = args.out.resolve(), args.mathlib.resolve(), args.sysroot.resolve()
    driver = args.driver
    executable = (driver or sysroot / "bin" / "lean").resolve()
    require(executable.is_file(), f"Missing pinned compiler or driver: {executable}")
    require(not out.exists(), f"Output directory already exists: {out}")
    require(out.parent.is_dir(), f"Missing output parent: {out.parent}")
    actual = subprocess.check_output(["git", "--no-optional-locks", "-C", str(ml), "rev-parse", "HEAD"],
                                     text=True).strip()
    require(actual == MATHLIB, f"Wrong mathlib commit: {actual}")
    require(not subprocess.check_output(["git", "--no-optional-locks", "-C", str(ml), "status", "--porcelain",
                                         "--untracked-files=no"]).strip(),
            "Tracked mathlib source changes")
    libs = [sysroot / "lib/lean", ml / ".lake/build/lib/lean"]
    libs.extend(sorted(p.resolve() for p in (ml / ".lake/packages").glob("*/.lake/build/lib/lean")))
    if ml.parent.name == "packages":
        for extra in sorted(ml.parent.glob("*/.lake/build/lib/lean")):
            if extra.resolve() not in libs:
                libs.append(extra.resolve())
    env = dict(os.environ, LEAN_SYSROOT=str(sysroot),
               LEAN_PATH=os.pathsep.join(map(str, [objects, *libs[1:]])), LEAN_NUM_THREADS="2")
    command = [str(executable)]
    version = subprocess.check_output(command + ["--version"], env=env, text=True, cwd=objects)
    require(f"version {LEAN_VERSION}," in version, "Wrong Lean version")
    print(version.strip(), flush=True)
    print("Recording project objects and source files", flush=True)
    files = local_sources(root, objects, build_sources)
    compare_sources(root, mirror, files)
    print(f"Selected {len(files)} sources, SHA-256 {hash_tree(files, 0)}", flush=True)
    if build_sources:
        print("Using the verified byte-identical build source copy for timestamps only.", flush=True)
    if args.expect_sources:
        require(hash_tree(files, 0) == args.expect_sources, "Source manifest mismatch")
    stale = [n for n in files if files[n][4]]
    require(not args.strict_mtime or not stale, "Newer sources: " + ", ".join(sorted(stale)))
    if stale:
        print(f"NOTICE: {len(stale)} sources are newer than their compiled files. "
              "Re-elaborating those modules and comparing declaration records.", flush=True)
    # Work and report share a filesystem, so a failed audit cannot leave a PASS report.
    with tempfile.TemporaryDirectory(prefix=".proof-audit-", dir=out.parent) as d:
        work = Path(d)
        result = work / "report"
        result.mkdir()
        def run(title, args, cwd=objects):
            print(title, flush=True)
            lines = []
            with subprocess.Popen(command + ["-DwarningAsError=true", *map(str, args)],
                                  cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT) as cp:
                for line in cp.stdout:
                    print(line, end="", flush=True)
                    lines.append(line)
                status = cp.wait()
            require(status == 0, f"{title} failed (status {status})")
            return "".join(lines)
        rechecked = compare_newer(run, work, result, root, objects, files, stale)
        run("Elaborating independent restatements and typed controls",
            ["-R", HERE, "-o", work / "Types.olean", HERE / "Types.lean"])
        log = run("Walking proof terms and checking the fresh slice",
                  ["--run", HERE / "Walk.lean", work])
        check_type_controls(log)
        for name in NEGATIVE:
            require(f"Negative control rejected: {name}\n" in log, f"Untested control {name}")
        (result / "kernel.log").write_text(log, encoding="utf-8")
        print("Checking source origins and computing per-root reachability", flush=True)
        names, imported = modules(work, objects, files, libs)
        graph = Graph(work, names)
        receipt = (work / "kernel.ok").read_text().splitlines()
        require(receipt == [LEAN_VERSION, str(len(graph.names))], "Incomplete kernel replay")
        branches = (work / "branches.ok").read_text().splitlines()
        require(branches == [str(graph.scope.count(k)) for k in (3, 1, 2)],
                "Lean and Python disagree on the per-root closures")
        for root_id in range(2):
            size = graph.scope.count(1 << root_id) + graph.scope.count(3)
            for expected in (f"Starting independent fresh replay {root_id} with {size} records.",
                             f"Fresh replay {root_id}: {size} records checked."):
                require(log.splitlines().count(expected) == 1, f"Missing full replay: {expected}")
        require(files == local_sources(root, objects, build_sources), "Compiled artifacts or sources changed")
        compare_sources(root, mirror, files)
        stats = report(work, result, graph, files, imported, rechecked, audit_inputs, args)
        checksum_lines = [f"{digest(f)}  {f.name}\n" for f in sorted(result.iterdir())]
        (result / "SHA256SUMS").write_text("".join(checksum_lines), encoding="utf-8")
        result.rename(out)
    print(f"PASS: {stats['unique_replayed_nodes']} declarations replayed, "
          f"{stats['project_nodes']} project declarations")
    for name, r in stats["roots"].items():
        print(f"{name}: {r['reachable']} declarations, {len(r['axioms'])} axioms")
    print(f"Report: {out}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, OverflowError, subprocess.SubprocessError) as err:
        sys.exit(f"AUDIT FAILED: {err}")
