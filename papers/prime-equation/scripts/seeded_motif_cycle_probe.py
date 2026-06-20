#!/usr/bin/env python3
"""Seeded compact-dual motif cycle probe.

This is intentionally not a sieve and not a Gaussian coordinate enumerator.
It starts from only the deterministic defect seeds 2 and 5, treats the target
as an atom at the origin of a local D/S patch, and asks which motif cycles can
close without requiring a seeded-defect support node.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
import argparse
import math


Coord = tuple[int, int]

PAIR_RADII = (1, 3, 5, 7, 9, 11)
RUN_LENGTHS = (3, 4)
DIRS = (
    ("h", 1, 0),
    ("v", 0, 1),
    ("d+", 1, 1),
    ("d-", 1, -1),
)


@dataclass(frozen=True)
class Motif:
    family: str
    offsets: tuple[Coord, ...]


@dataclass(frozen=True)
class MotifInstance:
    family: str
    nodes: tuple[Coord, ...]


@dataclass
class ClosureField:
    labels: dict[Coord, str]
    motifs: list[MotifInstance]
    graph: dict[Coord, set[Coord]]
    rounds: int
    seed_defects: int
    derived_defects: int
    cycle_defects: int
    interior_radius: int


def motif_templates() -> list[Motif]:
    out: list[Motif] = []

    def add(family: str, offsets: list[Coord]) -> None:
        out.append(Motif(family, tuple(offsets)))

    for ox in (0, -2):
        for oy in (0, -2):
            add("square", [(ox, oy), (ox + 2, oy), (ox, oy + 2), (ox + 2, oy + 2)])

    for name, dx, dy in DIRS:
        for length in RUN_LENGTHS:
            for index in range(length):
                add(name, [(2 * (i - index) * dx, 2 * (i - index) * dy) for i in range(length)])
        for rho in PAIR_RADII:
            add(name, [(0, 0), (2 * rho * dx, 2 * rho * dy)])
            add(name, [(-2 * rho * dx, -2 * rho * dy), (0, 0)])

    for u, v in ((4, 2), (4, -2), (2, 4), (2, -4), (6, 2), (6, -2), (2, 6), (2, -6)):
        add("lift", [(0, 0), (u, v)])
        add("lift", [(-u, -v), (0, 0)])

    return out


def norm_mod10_from_residue(d: int, s: int) -> int:
    return ((d * d + s * s) // 2) % 10


def target_residues_mod20(n: int) -> list[Coord]:
    residue = n % 10
    out: list[Coord] = []
    for d in range(20):
        for s in range(20):
            if (d - s) % 2:
                continue
            if norm_mod10_from_residue(d, s) == residue:
                out.append((d, s))
    return out


def seed_defect_residue(norm_mod10: int) -> bool:
    return norm_mod10 % 2 == 0 or norm_mod10 % 5 == 0


def offset_seed_defect(target_residue: Coord, offset: Coord) -> bool:
    d, s = target_residue
    u, v = offset
    return seed_defect_residue(norm_mod10_from_residue((d + u) % 20, (s + v) % 20))


def compatible_motif(target_residue: Coord, anchor: Coord, motif: Motif) -> bool:
    for u, v in motif.offsets:
        node = (anchor[0] + u, anchor[1] + v)
        if node == (0, 0):
            continue
        if offset_seed_defect(target_residue, node):
            return False
    return True


def motif_span() -> int:
    return max(max(abs(d), abs(s)) for motif in motif_templates() for d, s in motif.offsets)


def offset_grid(radius: int) -> set[Coord]:
    return {(d, s) for d in range(-radius, radius + 1, 2) for s in range(-radius, radius + 1, 2)}


def build_motif_instances(radius: int) -> list[MotifInstance]:
    templates = motif_templates()
    universe = offset_grid(radius)
    out: list[MotifInstance] = []
    seen: set[tuple[Coord, ...]] = set()
    for anchor in universe:
        for motif in templates:
            nodes = tuple((anchor[0] + u, anchor[1] + v) for u, v in motif.offsets)
            if any(node not in universe for node in nodes):
                continue
            key = tuple(sorted(nodes))
            if key in seen:
                continue
            seen.add(key)
            out.append(MotifInstance(motif.family, nodes))
    return out


def build_graph_from_motifs(motifs: list[MotifInstance], labels: dict[Coord, str]) -> dict[Coord, set[Coord]]:
    graph: dict[Coord, set[Coord]] = defaultdict(set)
    for motif in motifs:
        if any(labels[node] == "D" for node in motif.nodes):
            continue
        for i, a in enumerate(motif.nodes):
            for b in motif.nodes[i + 1 :]:
                if a == b:
                    continue
                graph[a].add(b)
                graph[b].add(a)
    return graph


def has_sufficient_cycle(
    graph: dict[Coord, set[Coord]],
    start: Coord,
    max_depth: int,
    area_threshold: float,
    state_limit: int,
) -> bool:
    if start not in graph:
        return False
    stack = deque([(start, [start], None)])
    states = 0
    while stack:
        states += 1
        if states > state_limit:
            # Do not create a false defect merely because this bounded search
            # ran out of budget.  The caller can raise the state limit/radius.
            return True
        current, path, prev = stack.pop()
        for nxt in graph.get(current, ()):
            if nxt == prev:
                continue
            if nxt == start and len(path) >= 4:
                if polygon_area(path) >= area_threshold:
                    return True
                continue
            if nxt in path or len(path) >= max_depth:
                continue
            stack.append((nxt, path + [nxt], current))
    return False


def close_seeded_field(
    target_residue: Coord,
    radius: int,
    max_depth: int,
    area_threshold: float,
    state_limit: int,
) -> ClosureField:
    span = motif_span()
    interior_radius = max(0, radius - span)
    labels: dict[Coord, str] = {}
    seed_defects = 0
    for coord in offset_grid(radius):
        if coord != (0, 0) and offset_seed_defect(target_residue, coord):
            labels[coord] = "D"
            seed_defects += 1
        else:
            labels[coord] = "U"

    motifs = build_motif_instances(radius)
    derived_defects = 0
    cycle_defects = 0
    rounds = 0
    while True:
        rounds += 1
        live_motifs = [motif for motif in motifs if all(labels[node] != "D" for node in motif.nodes)]
        support_count: dict[Coord, int] = defaultdict(int)
        for motif in live_motifs:
            for node in motif.nodes:
                support_count[node] += 1

        changed = False
        for coord, label in list(labels.items()):
            if label == "D":
                continue
            if max(abs(coord[0]), abs(coord[1])) > interior_radius:
                continue
            if support_count.get(coord, 0) == 0:
                labels[coord] = "D"
                derived_defects += 1
                changed = True

        graph = build_graph_from_motifs(live_motifs, labels)
        for coord, label in list(labels.items()):
            if label == "D":
                continue
            if max(abs(coord[0]), abs(coord[1])) > interior_radius:
                continue
            if not has_sufficient_cycle(graph, coord, max_depth, area_threshold, state_limit):
                labels[coord] = "D"
                cycle_defects += 1
                changed = True
        motifs = live_motifs
        if not changed:
            break

    graph = build_graph_from_motifs(motifs, labels)
    return ClosureField(
        labels=labels,
        motifs=motifs,
        graph=graph,
        rounds=rounds,
        seed_defects=seed_defects,
        derived_defects=derived_defects,
        cycle_defects=cycle_defects,
        interior_radius=interior_radius,
    )


def polygon_area(path: list[Coord]) -> float:
    if len(path) < 3:
        return 0.0
    total = 0
    for (x0, y0), (x1, y1) in zip(path, path[1:] + path[:1]):
        total += x0 * y1 - x1 * y0
    return abs(total) / 2.0


def cycle_search(field: ClosureField, max_depth: int, limit: int, start: Coord = (0, 0)) -> list[list[Coord]]:
    graph = field.graph
    if field.labels.get(start) == "D":
        return []
    cycles: list[list[Coord]] = []
    stack = deque([(start, [start], None)])
    seen_cycles: set[tuple[Coord, ...]] = set()
    while stack and len(cycles) < limit:
        current, path, prev = stack.pop()
        for nxt in graph.get(current, ()):
            if nxt == prev:
                continue
            if nxt == start and len(path) >= 4:
                cycle = path[:]
                key = canonical_cycle_key(cycle)
                if key not in seen_cycles:
                    seen_cycles.add(key)
                    cycles.append(cycle)
                continue
            if nxt in path or len(path) >= max_depth:
                continue
            stack.append((nxt, path + [nxt], current))
    cycles.sort(key=lambda c: (-polygon_area(c), len(c)))
    return cycles[:limit]


def canonical_cycle_key(cycle: list[Coord]) -> tuple[Coord, ...]:
    body = cycle[:]
    variants: list[tuple[Coord, ...]] = []
    for seq in (body, list(reversed(body))):
        for i in range(len(seq)):
            rotated = tuple(seq[i:] + seq[:i])
            variants.append(rotated)
    return min(variants)


def probe(n: int, radius: int, max_depth: int, limit: int, area_threshold: float, state_limit: int) -> None:
    if n % 2 == 0:
        print(f"target {n} classification D reason seed-defect-2")
        return
    if n % 5 == 0:
        print(f"target {n} classification D reason seed-defect-5")
        return

    residues = target_residues_mod20(n)
    print(
        f"target {n} target_residue_count {len(residues)} "
        f"seed_source 2,5 enumerate_core off area_threshold {area_threshold:g}"
    )
    best: list[tuple[float, Coord, ClosureField, list[Coord]]] = []
    residue_hits = 0
    certified_hits = 0
    for residue in residues:
        field = close_seeded_field(residue, radius, max_depth, area_threshold, state_limit)
        cycles = cycle_search(field, max_depth, limit)
        if cycles:
            residue_hits += 1
            area = polygon_area(cycles[0])
            if area >= area_threshold:
                certified_hits += 1
            best.append((area, residue, field, cycles[0]))
    best.sort(reverse=True, key=lambda row: row[0])
    classification = "A" if certified_hits > 0 else "D"
    reason = "closed-cycle" if classification == "A" else "no-sufficient-cycle"
    print(
        f"classification {classification} reason {reason} "
        f"certified_residue_hits {certified_hits} residue_hits {residue_hits} "
        f"radius {radius} max_depth {max_depth}"
    )
    for area, residue, field, cycle in best[:limit]:
        status = "certified" if area >= area_threshold else "subthreshold"
        print(
            f"cycle {status} residue={residue} area={area:g} length={len(cycle)} "
            f"rounds={field.rounds} seed_D={field.seed_defects} "
            f"derived_D={field.derived_defects} cycle_D={field.cycle_defects} "
            f"live_motifs={len(field.motifs)} "
            f"interior_radius={field.interior_radius} path={cycle}"
        )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("target", type=int)
    parser.add_argument("--radius", type=int, default=44)
    parser.add_argument("--max-depth", type=int, default=10)
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--area-threshold", type=float, default=4.0)
    parser.add_argument("--state-limit", type=int, default=20000)
    args = parser.parse_args()
    probe(args.target, args.radius, args.max_depth, args.limit, args.area_threshold, args.state_limit)


if __name__ == "__main__":
    main()
