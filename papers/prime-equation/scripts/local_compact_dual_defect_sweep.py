#!/usr/bin/env python3
"""Local compact-dual defect sweep near a high norm.

The D/S compact-dual field coordinates are the motif substrate.  They are used
to build the local support graph; they are not used as a factor oracle.

The active classifier is deliberately not a sieve:
  - no lower atom basis;
  - no sqrt(N) carrier table;
  - no Miller-Rabin or primality inside the classifier.

The classifier builds only the finite motif neighborhood of a requested target
norm range.  Defects are initialized by visible finite seed constraints
(ramified-2 and split-5 products).  Then compact-dual motif candidates create
local "walls": if two corners in the same local motif have a nontrivial gcd,
both corners are defects.  This is a local adjacency operation, not trial
division by a lower basis.

After this local defect closure, unresolved target nodes may be probed by
target-conditioned rectangle cycles: assume the target is an atom, draw closed
rectangles whose sides are valid support motifs, and reject any rectangle whose
support touches a known defect.  Enough surviving cycle area is reported as a
cycle atom certificate.  MR is run only after labels are fixed, and only as an
external audit.
"""

from __future__ import annotations

from collections import Counter, defaultdict
import argparse
import itertools
import math

A = "A"
D = "D"
U = "?"

DIRECTION_VECTORS = (
    ("h", (1, 0), "horizontal"),
    ("v", (0, 1), "vertical"),
    ("d+", (1, 1), "positive diagonal"),
    ("d-", (1, -1), "negative diagonal"),
)
DIRS = {name: vec for name, vec, _ in DIRECTION_VECTORS}

RUN_LENGTHS = (3, 4)
PAIR_RADII = (1, 3, 5, 7, 9, 11)
LIFTED_PAIR_VECTORS = (
    ("lift4x2+", (4, 2)),
    ("lift4x2-", (4, -2)),
    ("lift2x4+", (2, 4)),
    ("lift2x4-", (2, -4)),
    ("lift6x2+", (6, 2)),
    ("lift6x2-", (6, -2)),
    ("lift2x6+", (2, 6)),
    ("lift2x6-", (2, -6)),
)
COMPACT_CELL_RADIUS = 11
GRAPH_MARGIN_STEP = 2 * max(COMPACT_CELL_RADIUS, max(PAIR_RADII), max(RUN_LENGTHS))

MOTIF_LEDGER = (
    "square: mod-10 four-corner compact cell square",
    "h4/v4: mod-10 horizontal and vertical four-run families",
    "sq2: local four-corner 2 by 2 square",
    "h3/v3/d+3/d-3: three-point horizontal, vertical, and diagonal runs",
    "h4/v4/d+4/d-4: four-point horizontal, vertical, and diagonal runs",
    "rho{1,3,5,7,9,11}: odd-split pairs along h, v, d+, and d-",
    "lift{4x2,2x4,6x2,2x6}: lifted D/S classifier pairs and reflected signs",
    "rectangle-cycle: target-conditioned closed rectangles with motif side vectors and no failed support",
    "cell: compact-cell neighbor coverage up to Chebyshev radius 11",
)


def print_motif_grammar() -> None:
    print("compact-dual motif grammar")
    for row in MOTIF_LEDGER:
        print("-", row)


def pos_mod(n: int, m: int) -> int:
    return ((n % m) + m) % m


def coord_to_node(coord: tuple[int, int]) -> tuple[int, int, int] | None:
    D0, S0 = coord
    if (S0 - D0) % 2 or (S0 + D0) % 2:
        return None
    a = (S0 - D0) // 2
    b = (S0 + D0) // 2
    if a <= 0 or b < 0:
        return None
    n = a * a + b * b
    if not (((D0 & 1) and (S0 & 1)) or (D0 == 0 and S0 == 2)):
        return None
    return (a, b, n)


def node_to_coord(a: int, b: int) -> tuple[int, int]:
    return (b - a, a + b)


def enumerate_core(start: int, end: int) -> dict[tuple[int, int], tuple[int, int, int]]:
    nodes: dict[tuple[int, int], tuple[int, int, int]] = {}
    max_a = math.isqrt(end)
    for a in range(1, max_a + 1):
        lo2 = max(0, start - a * a)
        hi2 = end - a * a
        if hi2 < 0:
            continue
        lo = math.isqrt(lo2)
        if lo * lo < lo2:
            lo += 1
        hi = math.isqrt(hi2)
        for b in range(lo, hi + 1):
            n = a * a + b * b
            if start <= n <= end:
                coord = node_to_coord(a, b)
                if coord_to_node(coord) is not None:
                    nodes[coord] = (a, b, n)
    return nodes


def add_coord(
    coord: tuple[int, int],
    nodes: dict[tuple[int, int], tuple[int, int, int]],
    bounds: tuple[int, int, int, int] | None = None,
) -> None:
    if coord in nodes:
        return
    if bounds is not None:
        min_d, max_d, min_s, max_s = bounds
        D0, S0 = coord
        if D0 < min_d or D0 > max_d or S0 < min_s or S0 > max_s:
            return
    node = coord_to_node(coord)
    if node is not None:
        nodes[coord] = node


def graph_bounds(
    core: dict[tuple[int, int], tuple[int, int, int]],
    *,
    depth: int,
) -> tuple[int, int, int, int] | None:
    if not core:
        return None
    ds = [coord[0] for coord in core]
    ss = [coord[1] for coord in core]
    margin = GRAPH_MARGIN_STEP * (depth + 1)
    return (min(ds) - margin, max(ds) + margin, min(ss) - margin, max(ss) + margin)


def build_patch(core: dict[tuple[int, int], tuple[int, int, int]], depth: int = 2):
    nodes = dict(core)
    frontier = set(core)
    bounds = graph_bounds(core, depth=depth)
    for _ in range(depth):
        new_frontier = set()
        for D0, S0 in frontier:
            offsets = set()
            for dx, dy in DIRS.values():
                for step in range(-8, 9):
                    offsets.add((D0 + 2 * step * dx, S0 + 2 * step * dy))
                for rho in PAIR_RADII:
                    offsets.add((D0 + 2 * rho * dx, S0 + 2 * rho * dy))
                    offsets.add((D0 - 2 * rho * dx, S0 - 2 * rho * dy))
            for u in (-2, 0, 2):
                for v in (-2, 0, 2):
                    offsets.add((D0 + u, S0 + v))
            for radius in range(1, COMPACT_CELL_RADIUS + 1):
                for u in range(-radius, radius + 1):
                    for v in range(-radius, radius + 1):
                        if u == 0 and v == 0:
                            continue
                        if max(abs(u), abs(v)) != radius:
                            continue
                        offsets.add((D0 + 2 * u, S0 + 2 * v))
            for coord in offsets:
                before = len(nodes)
                add_coord(coord, nodes, bounds=bounds)
                if len(nodes) != before:
                    new_frontier.add(coord)
        frontier = new_frontier
    return nodes


def motif_candidates(
    nodes: dict[tuple[int, int], tuple[int, int, int]],
    *,
    anchors: set[tuple[int, int]] | None = None,
):
    coords = set(nodes)
    source = anchors if anchors is not None else coords
    motifs: list[tuple[str, tuple[tuple[int, int], ...]]] = []
    seen: set[tuple[tuple[int, int], ...]] = set()

    def add(kind: str, edge: tuple[tuple[int, int], ...]) -> None:
        if not all(x in coords for x in edge):
            return
        if anchors is not None and not any(x in anchors for x in edge):
            return
        key = tuple(sorted(edge))
        if key in seen:
            return
        seen.add(key)
        motifs.append((kind, edge))

    for D0, S0 in source:
        # Compact-dual family motif grammar.  These are classifier rules, not
        # UI affordances.
        for U in (D0 - 1, D0 + 1):
            if U % 10 != 0:
                continue
            for V in (S0 - 1, S0 + 1):
                if V % 10 != 0:
                    continue
                edge = ((U - 1, V - 1), (U + 1, V - 1), (U + 1, V + 1), (U - 1, V + 1))
                add("square", edge)

        if pos_mod(S0, 10) == 5:
            for C in (D0 - 3, D0 - 1, D0 + 1, D0 + 3):
                if C % 10 == 0:
                    edge = ((C - 3, S0), (C - 1, S0), (C + 1, S0), (C + 3, S0))
                    add("h4", edge)
        if pos_mod(D0, 10) == 5:
            for C in (S0 - 3, S0 - 1, S0 + 1, S0 + 3):
                if C % 10 == 0:
                    edge = ((D0, C - 3), (D0, C - 1), (D0, C + 1), (D0, C + 3))
                    add("v4", edge)

        for ox in (0, -2):
            for oy in (0, -2):
                edge = (
                    (D0 + ox, S0 + oy),
                    (D0 + ox + 2, S0 + oy),
                    (D0 + ox, S0 + oy + 2),
                    (D0 + ox + 2, S0 + oy + 2),
                )
                add("sq2", edge)
        for name, (dx, dy) in DIRS.items():
            for length in RUN_LENGTHS:
                for index in range(length):
                    origin = (D0 - 2 * index * dx, S0 - 2 * index * dy)
                    edge = tuple((origin[0] + 2 * i * dx, origin[1] + 2 * i * dy) for i in range(length))
                    add(f"{name}{length}", edge)
            for rho in PAIR_RADII:
                edge = ((D0, S0), (D0 + 2 * rho * dx, S0 + 2 * rho * dy))
                add(f"rho{rho}:{name}", edge)
                edge = ((D0 - 2 * rho * dx, S0 - 2 * rho * dy), (D0, S0))
                add(f"rho{rho}:{name}", edge)
        for name, (dx, dy) in LIFTED_PAIR_VECTORS:
            edge = ((D0, S0), (D0 + dx, S0 + dy))
            add(name, edge)
            edge = ((D0 - dx, S0 - dy), (D0, S0))
            add(name, edge)

    for D0, S0 in source:
        for radius in range(1, COMPACT_CELL_RADIUS + 1):
            for u in range(-radius, radius + 1):
                for v in range(-radius, radius + 1):
                    if u == 0 and v == 0:
                        continue
                    if max(abs(u), abs(v)) != radius:
                        continue
                    edge = ((D0, S0), (D0 + 2 * u, S0 + 2 * v))
                    add("cell", edge)
    return motifs


def support_step_vectors() -> tuple[tuple[str, tuple[int, int]], ...]:
    vectors: list[tuple[str, tuple[int, int]]] = []
    seen: set[tuple[int, int]] = set()

    def add(name: str, dx: int, dy: int) -> None:
        if (dx, dy) == (0, 0) or (dx, dy) in seen:
            return
        seen.add((dx, dy))
        vectors.append((name, (dx, dy)))

    def add_signed(name: str, dx: int, dy: int) -> None:
        add(name + "+", dx, dy)
        add(name + "-", -dx, -dy)

    for name, (dx, dy) in DIRS.items():
        for rho in PAIR_RADII:
            add_signed(f"rho{rho}:{name}", 2 * rho * dx, 2 * rho * dy)
    for name, (dx, dy) in LIFTED_PAIR_VECTORS:
        add_signed(name, dx, dy)
    return tuple(vectors)


SUPPORT_STEP_VECTORS = support_step_vectors()


def rectangle_cycle_probe(
    target_coord: tuple[int, int],
    patch: dict[tuple[int, int], tuple[int, int, int]],
    labels: dict[tuple[int, int], str],
    *,
    max_cycles: int = 64,
) -> dict[str, object]:
    """Find target-anchored rectangle cycles from valid support motifs.

    The target coordinate is provisionally treated as an atom.  Every other
    rectangle corner must exist in the local compact-dual patch and must not be
    a known defect.  Side vectors must be valid support motif vectors, and the
    two side directions must be orthogonal in the D/S field, so the closure is a
    rectangle rather than an arbitrary parallelogram.
    """

    if target_coord not in patch:
        return {"cycles": [], "count": 0, "area": 0.0, "max_area": 0.0, "families": set()}

    def compatible(coord: tuple[int, int]) -> bool:
        return coord in patch and (coord == target_coord or labels.get(coord) != D)

    cycles: list[dict[str, object]] = []
    seen: set[tuple[tuple[int, int], ...]] = set()
    families: set[str] = set()
    D0, S0 = target_coord
    for i, (name_u, (ux, uy)) in enumerate(SUPPORT_STEP_VECTORS):
        for name_v, (vx, vy) in SUPPORT_STEP_VECTORS[i + 1 :]:
            det = ux * vy - uy * vx
            if det == 0:
                continue
            if ux * vx + uy * vy != 0:
                continue
            corners = (
                target_coord,
                (D0 + ux, S0 + uy),
                (D0 + ux + vx, S0 + uy + vy),
                (D0 + vx, S0 + vy),
            )
            if len(set(corners)) != 4 or not all(compatible(coord) for coord in corners):
                continue
            key = tuple(sorted(corners))
            if key in seen:
                continue
            seen.add(key)
            area = abs(det) / 4.0
            cycles.append(
                {
                    "corners": corners,
                    "area": area,
                    "vectors": (name_u, name_v),
                    "norms": tuple(patch[coord][2] for coord in corners),
                }
            )
            families.add(name_u)
            families.add(name_v)
    cycles.sort(key=lambda row: (-float(row["area"]), row["vectors"]))
    if max_cycles:
        cycles = cycles[:max_cycles]
    total_area = sum(float(row["area"]) for row in cycles)
    max_area = max((float(row["area"]) for row in cycles), default=0.0)
    return {
        "cycles": cycles,
        "count": len(cycles),
        "area": total_area,
        "max_area": max_area,
        "families": families,
    }


def initial_defect_reason(node: tuple[int, int, int]) -> str | None:
    _, _, n = node
    if n % 2 == 0:
        return "seed defect: ramified-2 product"
    if n % 5 == 0:
        return "seed defect: split-5 product"
    return None


def motif_family(kind: str) -> str:
    if kind.startswith("d+"):
        return "d+"
    if kind.startswith("d-"):
        return "d-"
    if kind.startswith("h"):
        return "h"
    if kind.startswith("v"):
        return "v"
    if kind in {"sq2", "square"}:
        return "square"
    return kind


def primitive_node(coord: tuple[int, int]) -> bool:
    node = coord_to_node(coord)
    if node is None:
        return False
    a, b, _ = node
    return math.gcd(a, b) == 1


def classify(
    start: int,
    width: int,
    *,
    patch_depth: int = 2,
    use_gcd_walls: bool = False,
    use_fiber_defect_closure: bool = False,
    use_primitive_split_closure: bool = False,
):
    end = start + width - 1
    core = enumerate_core(start, end)
    patch = build_patch(core, depth=patch_depth)
    motifs = motif_candidates(patch, anchors=set(core))

    labels: dict[tuple[int, int], str] = {}
    reasons: dict[tuple[int, int], list[str]] = defaultdict(list)
    by_norm: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for coord, (_, _, n) in patch.items():
        by_norm[n].append(coord)
    core_by_norm: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for coord, (_, _, n) in core.items():
        core_by_norm[n].append(coord)

    def mark_defect(coord: tuple[int, int], reason: str) -> bool:
        if labels.get(coord) == D:
            return False
        previous = labels.get(coord)
        labels[coord] = D
        if previous == A:
            reasons[coord].append("override atom score: " + reason)
        else:
            reasons[coord].append(reason)
        return True

    def mark_atom(coord: tuple[int, int], reason: str) -> bool:
        if labels.get(coord) is not None:
            return False
        labels[coord] = A
        reasons[coord].append(reason)
        return True

    def note(coord: tuple[int, int], reason: str) -> None:
        if reason not in reasons[coord]:
            reasons[coord].append(reason)

    for coord, node in patch.items():
        seed_reason = initial_defect_reason(node)
        if seed_reason is not None:
            mark_defect(coord, seed_reason)

    rounds = 0
    round_log: list[dict[str, int]] = []
    while True:
        changed = False
        delta = Counter()
        # Re-apply all old rules after every new classification.  The fiber
        # rules are only applied on complete core fibers; the patch remains
        # context, not a scored object.
        if use_fiber_defect_closure:
            for n, fiber in core_by_norm.items():
                if any(labels.get(coord) == D for coord in fiber):
                    for coord in fiber:
                        if mark_defect(coord, f"same-norm closure from N={n}"):
                            changed = True
                            delta["same_norm_core"] += 1
                elif len(fiber) > 2:
                    for coord in fiber:
                        if mark_defect(coord, f"compact-dual fiber defect: {len(fiber)} reps"):
                            changed = True
                            delta["fiber_defect"] += 1
                elif len(fiber) == 2:
                    for coord in fiber:
                        note(coord, "split-fiber candidate: 2 reps, needs positive closure certificate")

        if use_fiber_defect_closure:
            defect_norms = {patch[coord][2] for coord, label in labels.items() if label == D}
            for n in defect_norms:
                for coord in by_norm[n]:
                    if mark_defect(coord, f"same-norm closure from N={n}"):
                        changed = True
                        delta["same_norm_patch"] += 1
        if use_gcd_walls:
            for kind, motif in motifs:
                for x, y in itertools.combinations(motif, 2):
                    nx = patch[x][2]
                    ny = patch[y][2]
                    g = math.gcd(nx, ny)
                    if g <= 1 or g >= min(nx, ny):
                        continue
                    for z in (x, y):
                        if mark_defect(z, f"motif wall {kind}, gcd={g}"):
                            changed = True
                            delta["motif_wall"] += 1

        atom_witnesses: dict[tuple[int, int], set[str]] = defaultdict(set)
        atom_witness_kinds: dict[tuple[int, int], list[str]] = defaultdict(list)
        for kind, motif in motifs:
            if len(motif) < 3:
                continue
            unresolved = [coord for coord in motif if labels.get(coord) is None]
            if len(unresolved) != 1:
                continue
            if all(labels.get(coord) == D for coord in motif if coord != unresolved[0]):
                atom_witnesses[unresolved[0]].add(motif_family(kind))
                atom_witness_kinds[unresolved[0]].append(kind)

        for coord, families in atom_witnesses.items():
            if len(families) < 2:
                continue
            kinds = ",".join(sorted(set(atom_witness_kinds[coord]))[:4])
            if mark_atom(coord, f"atom: adjacent defect radius closed: {kinds}"):
                changed = True
                delta["defect_radius_complete"] += 1

        if use_primitive_split_closure:
            for n, fiber in core_by_norm.items():
                if len(fiber) != 2:
                    continue
                if any(labels.get(coord) == D for coord in fiber):
                    continue
                if not all(primitive_node(coord) for coord in fiber):
                    continue
                for coord in fiber:
                    if mark_atom(coord, "atom: primitive split fiber after defect closure"):
                        changed = True
                        delta["primitive_split_atom"] += 1

        round_log.append(dict(delta))
        rounds += 1
        if not changed:
            break

    scored_labels = dict(labels)
    for coord in core:
        scored_labels.setdefault(coord, U)
        if scored_labels[coord] == U:
            note(coord, "unscored: dependency cone not closed or closure certificate absent")

    return core, patch, motifs, scored_labels, reasons, rounds, round_log


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic for < 2^64, enough for the requested 10^12 audit.
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def truth_label(node: tuple[int, int, int]) -> str:
    a, b, n = node
    if n == 2:
        return A
    if b == 0:
        return A if a % 4 == 3 and is_probable_prime(a) else D
    return A if n % 4 == 1 and is_probable_prime(n) else D


def run_once(
    start: int,
    width: int,
    *,
    patch_depth: int,
    interior_margin: int,
    cycle_area_threshold: float = 4.0,
    use_gcd_walls: bool = False,
    use_fiber_defect_closure: bool = False,
    use_primitive_split_closure: bool = False,
    truth_audit: bool = False,
):
    core, patch, motifs, labels, reasons, rounds, round_log = classify(
        start,
        width,
        patch_depth=patch_depth,
        use_gcd_walls=use_gcd_walls,
        use_fiber_defect_closure=use_fiber_defect_closure,
        use_primitive_split_closure=use_primitive_split_closure,
    )
    for coord in core:
        if labels.get(coord) == U:
            probe = rectangle_cycle_probe(coord, patch, labels)
            if float(probe["area"]) >= cycle_area_threshold:
                labels[coord] = A
                reasons[coord].append(
                    f"atom: rectangle cycle closure area={float(probe['area']):.1f}"
                )
    audit_start = start + interior_margin
    audit_end = start + width - 1 - interior_margin
    interior = {
        coord: node for coord, node in core.items()
        if audit_start <= node[2] <= audit_end
    }
    wrong = []
    unscored = []
    for coord, node in interior.items():
        if labels[coord] == U:
            unscored.append((coord, node, reasons[coord][:3]))
            continue
        if truth_audit:
            true = truth_label(node)
            if labels[coord] != true:
                wrong.append((coord, node, labels[coord], true, reasons[coord][:3]))
    counts = Counter(labels[coord] for coord in interior)
    return {
        "start": start,
        "width": width,
        "interior_margin": interior_margin,
        "audit_start": audit_start,
        "audit_end": audit_end,
        "core": core,
        "patch": patch,
        "motifs": motifs,
        "labels": labels,
        "reasons": reasons,
        "rounds": rounds,
        "round_log": round_log,
        "interior": interior,
        "wrong": wrong,
        "unscored": unscored,
        "counts": counts,
        "truth_audit": truth_audit,
    }


def print_result(result) -> None:
    start = result["start"]
    width = result["width"]
    audit_start = result["audit_start"]
    audit_end = result["audit_end"]
    core = result["core"]
    patch = result["patch"]
    motifs = result["motifs"]
    labels = result["labels"]
    reasons = result["reasons"]
    rounds = result["rounds"]
    round_log = result["round_log"]
    interior = result["interior"]
    wrong = result["wrong"]
    unscored = result["unscored"]
    counts = result["counts"]
    truth_audit = result["truth_audit"]
    print(
        f"range=[{start},{start+width-1}] interior=[{audit_start},{audit_end}] "
        f"width={width} core={len(core)} interior_core={len(interior)} "
        f"patch={len(patch)} motifs={len(motifs)} rounds={rounds} "
        f"A={counts[A]} D={counts[D]} U={counts[U]} wrong={len(wrong)}"
        f" truth_audit={'on' if truth_audit else 'off'}"
    )
    print("round_log")
    for i, row in enumerate(round_log, 1):
        print(i, row)
    print("classified_sample")
    for coord, node in sorted(interior.items(), key=lambda kv: (kv[1][2], kv[1][0], kv[1][1]))[:20]:
        print(coord, node, labels[coord], reasons[coord][:2])
    if wrong:
        print("wrong_sample")
        for row in wrong[:20]:
            print(row)
    if unscored:
        print("unscored_sample")
        for row in unscored[:20]:
            print(row)


def audit(
    start: int,
    width: int,
    *,
    patch_depth: int = 2,
    interior_margin: int = 120,
    cycle_area_threshold: float = 4.0,
    auto_extend: bool = False,
    max_width: int | None = None,
    use_gcd_walls: bool = False,
    use_fiber_defect_closure: bool = False,
    use_primitive_split_closure: bool = False,
    truth_audit: bool = False,
):
    current_width = width
    current_margin = interior_margin
    while True:
        result = run_once(
            start,
            current_width,
            patch_depth=patch_depth,
            interior_margin=current_margin,
            cycle_area_threshold=cycle_area_threshold,
            use_gcd_walls=use_gcd_walls,
            use_fiber_defect_closure=use_fiber_defect_closure,
            use_primitive_split_closure=use_primitive_split_closure,
            truth_audit=truth_audit,
        )
        if not auto_extend or not result["unscored"]:
            print_result(result)
            return
        next_width = current_width * 2
        if max_width is not None and next_width > max_width:
            print_result(result)
            print(f"auto_extend stopped: next_width={next_width} exceeds max_width={max_width}")
            return
        current_width = next_width
        current_margin = current_width // 4


def audit_target(
    target: int,
    *,
    context_radius: int = 500,
    patch_depth: int = 1,
    auto_extend: bool = True,
    max_radius: int | None = None,
    adjacent_limit: int = 16,
    cycle_area_threshold: float = 4.0,
    cycle_sample: int = 6,
    use_gcd_walls: bool = False,
    use_fiber_defect_closure: bool = False,
    use_primitive_split_closure: bool = False,
    truth_audit: bool = False,
) -> None:
    """Classify one requested norm using adjacent-centered local restarts.

    A split fiber can keep asking for a larger symmetric window without adding
    information.  Before expanding, restart the compact-dual patch from nearby
    integer centers and inspect whether the original target collapses under the
    adjacent motif cone.
    """

    def center_offsets(radius: int) -> list[int]:
        limit = max(1, min(adjacent_limit, radius))
        offsets: list[int] = []
        for step in range(1, limit + 1):
            offsets.append(step)
            offsets.append(-step)
        offsets.append(0)
        return offsets

    def run_center(center: int, radius: int):
        start = center - radius
        width = 2 * radius + 1
        core, patch, motifs, labels, reasons, rounds, round_log = classify(
            start,
            width,
            patch_depth=patch_depth,
            use_gcd_walls=use_gcd_walls,
            use_fiber_defect_closure=use_fiber_defect_closure,
            use_primitive_split_closure=use_primitive_split_closure,
        )
        return {
            "center": center,
            "start": start,
            "width": width,
            "core": core,
            "patch": patch,
            "motifs": motifs,
            "labels": labels,
            "reasons": reasons,
            "rounds": rounds,
            "round_log": round_log,
        }

    def target_rows(result):
        return [
            (coord, node) for coord, node in result["core"].items()
            if node[2] == target
        ]

    def cycle_result(result, coord: tuple[int, int]) -> dict[str, object]:
        return rectangle_cycle_probe(coord, result["patch"], result["labels"])

    def cycle_certifies(result, coord: tuple[int, int]) -> bool:
        if result["labels"].get(coord) == D:
            return False
        probe = cycle_result(result, coord)
        return float(probe["area"]) >= cycle_area_threshold

    def unresolved_rows(result, rows):
        labels = result["labels"]
        return [
            coord for coord, _ in rows
            if labels[coord] == U and not cycle_certifies(result, coord)
        ]

    def print_target_final(result, rows) -> None:
        labels = result["labels"]
        reasons = result["reasons"]
        start = result["start"]
        width = result["width"]
        center = result["center"]
        wrong = []
        for coord, node in rows:
            if labels[coord] == U or not truth_audit:
                continue
            true = truth_label(node)
            if labels[coord] != true:
                wrong.append((coord, node, labels[coord], true))
        counts = Counter(labels[coord] for coord, _ in rows)
        print(
            f"target={target} center={center} offset={center-target} "
            f"context=[{start},{start+width-1}] radius={radius} reps={len(rows)} "
            f"A={counts[A]} D={counts[D]} U={counts[U]} wrong={len(wrong)}"
            f" truth_audit={'on' if truth_audit else 'off'}"
        )
        print("round_log")
        for i, row in enumerate(result["round_log"], 1):
            print(i, row)
        print("target_fiber")
        for coord, node in sorted(rows, key=lambda kv: (kv[1][0], kv[1][1])):
            probe = cycle_result(result, coord)
            cycle_label = D if labels[coord] == D else (A if float(probe["area"]) >= cycle_area_threshold else U)
            effective_label = labels[coord] if labels[coord] != U else cycle_label
            print(coord, node, labels[coord], "cycle", cycle_label, "effective", effective_label, reasons[coord][:4])
            print(
                "  rectangle_cycles "
                f"count={probe['count']} area={float(probe['area']):.1f} "
                f"max_area={float(probe['max_area']):.1f} "
                f"families={len(probe['families'])} threshold={cycle_area_threshold:.1f}"
            )
            for cycle in list(probe["cycles"])[:cycle_sample]:
                print(
                    "   rect "
                    f"area={float(cycle['area']):.1f} "
                    f"vectors={cycle['vectors']} "
                    f"corners={cycle['corners']} "
                    f"norms={cycle['norms']}"
                )
        if wrong:
            print("wrong_sample")
            for row in wrong:
                print(row)

    radius = context_radius
    while True:
        last_result = None
        last_rows = None
        for offset in center_offsets(radius):
            center = target + offset
            result = run_center(center, radius)
            last_result = result
            rows = target_rows(result)
            last_rows = rows
            print(
                f"target_pass target={target} center={center} offset={offset} "
                f"radius={radius} context=[{result['start']},{result['start']+result['width']-1}]"
            )
            if not rows:
                print("target_status no visible compact-dual norm fiber in this context")
                continue
            unresolved = unresolved_rows(result, rows)
            counts = Counter(result["labels"][coord] for coord, _ in rows)
            print(
                f"target_status reps={len(rows)} A={counts[A]} D={counts[D]} U={counts[U]}"
            )
            if not auto_extend or not unresolved:
                print_target_final(result, rows)
                return

        if last_result is not None and last_rows == []:
            print(
                f"target={target} radius={radius} "
                "status=no visible compact-dual norm fiber"
            )
            return

        next_radius = radius * 2
        if max_radius is not None and next_radius > max_radius:
            assert last_result is not None
            print(
                f"target={target} unresolved with radius={radius}; "
                f"adjacent_restarts={len(center_offsets(radius))}; "
                f"next_radius={next_radius} exceeds max_radius={max_radius}"
            )
            if last_rows:
                print_target_final(last_result, last_rows)
            return
        radius = next_radius


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--list-motifs", action="store_true", help="print the compact-dual motif grammar")
    parser.add_argument("--target", type=int, help="classify one requested norm")
    parser.add_argument("--start", type=int, default=10**12)
    parser.add_argument("--width", type=int, default=1000)
    parser.add_argument("--patch-depth", type=int, default=2)
    parser.add_argument("--interior-margin", type=int, default=120)
    parser.add_argument("--auto-extend", action="store_true")
    parser.add_argument("--no-target-auto-extend", action="store_true")
    parser.add_argument("--max-width", type=int)
    parser.add_argument("--context-radius", type=int, default=500)
    parser.add_argument("--max-radius", type=int)
    parser.add_argument("--adjacent-limit", type=int, default=16)
    parser.add_argument("--cycle-area-threshold", type=float, default=4.0)
    parser.add_argument("--cycle-sample", type=int, default=6)
    parser.add_argument("--gcd-walls", action="store_true", help="enable optional motif-pair gcd wall audit rule")
    parser.add_argument("--truth-audit", action="store_true", help="run MR/truth labels after classification")
    parser.add_argument("--gaussian-coordinates", action="store_true", help="deprecated no-op; D/S field coordinates are the motif substrate")
    parser.add_argument("--fiber-defect", action="store_true", help="enable non-motif same-fiber defect closure")
    parser.add_argument("--primitive-split", action="store_true", help="enable non-motif primitive split closure")
    args = parser.parse_args()
    if args.list_motifs:
        print_motif_grammar()
        return
    if args.target is not None:
        audit_target(
            args.target,
            context_radius=args.context_radius,
            patch_depth=args.patch_depth,
            auto_extend=not args.no_target_auto_extend,
            max_radius=args.max_radius,
            adjacent_limit=args.adjacent_limit,
            cycle_area_threshold=args.cycle_area_threshold,
            cycle_sample=args.cycle_sample,
            use_gcd_walls=args.gcd_walls,
            use_fiber_defect_closure=args.fiber_defect,
            use_primitive_split_closure=args.primitive_split,
            truth_audit=args.truth_audit,
        )
        return
    audit(
        args.start,
        args.width,
        patch_depth=args.patch_depth,
        interior_margin=args.interior_margin,
        cycle_area_threshold=args.cycle_area_threshold,
        auto_extend=args.auto_extend,
        max_width=args.max_width,
        use_gcd_walls=args.gcd_walls,
        use_fiber_defect_closure=args.fiber_defect,
        use_primitive_split_closure=args.primitive_split,
        truth_audit=args.truth_audit,
    )


if __name__ == "__main__":
    main()
