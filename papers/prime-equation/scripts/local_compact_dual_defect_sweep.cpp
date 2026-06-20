#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Compiled compact-dual defect sweep.
//
// This is a C++ translation of local_compact_dual_defect_sweep.py for speed
// tests.  The D/S compact-dual field coordinates are the motif substrate:
// they build local support, not a factor oracle.
//
// The active path intentionally keeps the classifier local:
//   - no trial division/sieve inside the classifier;
//   - no Miller-Rabin inside the classifier;
//   - MR appears only in truth_label(), used after classification as an audit.

namespace {

constexpr char A_LABEL = 'A';
constexpr char D_LABEL = 'D';
constexpr char U_LABEL = '?';
constexpr int COMPACT_CELL_RADIUS = 11;
constexpr int PAIR_RADII[] = {1, 3, 5, 7, 9, 11};
constexpr int RUN_LENGTHS[] = {3, 4};
constexpr int GRAPH_MARGIN_STEP = 2 * COMPACT_CELL_RADIUS;

struct Coord {
    long long d = 0;
    long long s = 0;
    bool operator==(const Coord& other) const { return d == other.d && s == other.s; }
    bool operator<(const Coord& other) const {
        if (d != other.d) return d < other.d;
        return s < other.s;
    }
};

struct CoordHash {
    std::size_t operator()(const Coord& c) const {
        auto x = static_cast<std::uint64_t>(c.d) + 0x9e3779b97f4a7c15ULL;
        auto y = static_cast<std::uint64_t>(c.s) + 0xbf58476d1ce4e5b9ULL;
        x ^= y + 0x9e3779b97f4a7c15ULL + (x << 6) + (x >> 2);
        return static_cast<std::size_t>(x);
    }
};

struct Node {
    std::uint64_t a = 0;
    std::uint64_t b = 0;
    std::uint64_t n = 0;
};

struct Dir {
    const char* name;
    int dx;
    int dy;
};

const std::vector<Dir> DIRS = {
    {"h", 1, 0},
    {"v", 0, 1},
    {"d+", 1, 1},
    {"d-", 1, -1},
};

enum class Family : std::uint8_t {
    H = 0,
    V = 1,
    DP = 2,
    DM = 3,
    SQUARE = 4,
    CELL = 5,
    LIFT = 6,
};

std::uint32_t family_bit(Family family) {
    return 1u << static_cast<std::uint8_t>(family);
}

Family dir_family(std::string_view name) {
    if (name == "v") return Family::V;
    if (name == "d+") return Family::DP;
    if (name == "d-") return Family::DM;
    return Family::H;
}

const char* family_name(Family family) {
    switch (family) {
        case Family::H: return "h";
        case Family::V: return "v";
        case Family::DP: return "d+";
        case Family::DM: return "d-";
        case Family::SQUARE: return "square";
        case Family::CELL: return "cell";
        case Family::LIFT: return "lift";
    }
    return "?";
}

std::string family_mask_string(std::uint32_t mask) {
    if (mask == 0) return "-";
    std::string out;
    for (Family family : {Family::H, Family::V, Family::DP, Family::DM, Family::SQUARE, Family::CELL, Family::LIFT}) {
        if ((mask & family_bit(family)) == 0) continue;
        if (!out.empty()) out += ",";
        out += family_name(family);
    }
    return out.empty() ? "-" : out;
}

struct Motif {
    Family family = Family::CELL;
    std::array<Coord, 4> edge{};
    std::uint8_t len = 0;
};

struct MotifTemplate {
    Family family = Family::CELL;
    std::array<Coord, 4> offsets{};
    std::uint8_t len = 0;
};

struct SupportStep {
    std::string name;
    Coord delta{};
    Family family = Family::CELL;
};

const std::vector<MotifTemplate>& fixed_motif_templates() {
    static const std::vector<MotifTemplate> templates = [] {
        std::vector<MotifTemplate> out;
        out.reserve(128);
        auto add2 = [&](Family family, Coord a, Coord b) {
            out.push_back(MotifTemplate{family, std::array<Coord, 4>{a, b, Coord{}, Coord{}}, 2});
        };
        auto add4 = [&](Family family, Coord a, Coord b, Coord c, Coord d) {
            out.push_back(MotifTemplate{family, std::array<Coord, 4>{a, b, c, d}, 4});
        };

        for (int ox : {0, -2}) {
            for (int oy : {0, -2}) {
                add4(Family::SQUARE,
                     Coord{ox, oy}, Coord{ox + 2, oy},
                     Coord{ox, oy + 2}, Coord{ox + 2, oy + 2});
            }
        }

        for (const auto& dir : DIRS) {
            Family family = dir_family(dir.name);
            for (int length : RUN_LENGTHS) {
                for (int index = 0; index < length; ++index) {
                    std::array<Coord, 4> edge{};
                    for (int i = 0; i < length; ++i) {
                        edge[i] = Coord{2LL * (i - index) * dir.dx, 2LL * (i - index) * dir.dy};
                    }
                    out.push_back(MotifTemplate{family, edge, static_cast<std::uint8_t>(length)});
                }
            }
            for (int rho : PAIR_RADII) {
                add2(family, Coord{0, 0}, Coord{2LL * rho * dir.dx, 2LL * rho * dir.dy});
                add2(family, Coord{-2LL * rho * dir.dx, -2LL * rho * dir.dy}, Coord{0, 0});
            }
        }
        for (Coord offset : {
                 Coord{4, 2}, Coord{4, -2}, Coord{2, 4}, Coord{2, -4},
                 Coord{6, 2}, Coord{6, -2}, Coord{2, 6}, Coord{2, -6}
             }) {
            add2(Family::LIFT, Coord{0, 0}, offset);
            add2(Family::LIFT, Coord{-offset.d, -offset.s}, Coord{0, 0});
        }
        return out;
    }();
    return templates;
}

const std::vector<SupportStep>& support_step_vectors() {
    static const std::vector<SupportStep> steps = [] {
        std::vector<SupportStep> out;
        std::set<Coord> seen;
        auto add = [&](std::string name, Coord delta, Family family) {
            if ((delta.d == 0 && delta.s == 0) || seen.find(delta) != seen.end()) return;
            seen.insert(delta);
            out.push_back(SupportStep{std::move(name), delta, family});
        };
        auto add_signed = [&](const std::string& name, Coord delta, Family family) {
            add(name + "+", delta, family);
            add(name + "-", Coord{-delta.d, -delta.s}, family);
        };
        for (const auto& dir : DIRS) {
            Family family = dir_family(dir.name);
            for (int rho : PAIR_RADII) {
                add_signed(
                    std::string("rho") + std::to_string(rho) + ":" + dir.name,
                    Coord{2LL * rho * dir.dx, 2LL * rho * dir.dy},
                    family
                );
            }
        }
        for (const auto& row : {
                 std::pair<const char*, Coord>{"lift4x2+", Coord{4, 2}},
                 std::pair<const char*, Coord>{"lift4x2-", Coord{4, -2}},
                 std::pair<const char*, Coord>{"lift2x4+", Coord{2, 4}},
                 std::pair<const char*, Coord>{"lift2x4-", Coord{2, -4}},
                 std::pair<const char*, Coord>{"lift6x2+", Coord{6, 2}},
                 std::pair<const char*, Coord>{"lift6x2-", Coord{6, -2}},
                 std::pair<const char*, Coord>{"lift2x6+", Coord{2, 6}},
                 std::pair<const char*, Coord>{"lift2x6-", Coord{2, -6}},
             }) {
            add_signed(row.first, row.second, Family::LIFT);
        }
        return out;
    }();
    return steps;
}

struct MotifData {
    std::vector<Motif> witness_motifs;
    std::vector<Coord> wall_defects;
    std::uint64_t wall_pair_checks = 0;
};

struct EdgeKey {
    std::array<Coord, 4> coords{};
    std::uint8_t len = 0;

    bool operator==(const EdgeKey& other) const {
        if (len != other.len) return false;
        for (std::uint8_t i = 0; i < len; ++i) {
            if (!(coords[i] == other.coords[i])) return false;
        }
        return true;
    }
};

struct EdgeKeyHash {
    std::size_t operator()(const EdgeKey& key) const {
        CoordHash coord_hash;
        std::size_t h = key.len;
        for (std::uint8_t i = 0; i < key.len; ++i) {
            std::size_t x = coord_hash(key.coords[i]);
            h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct ClassifyResult {
    std::uint64_t start = 0;
    std::uint64_t end = 0;
    std::unordered_map<Coord, Node, CoordHash> core;
    std::unordered_map<Coord, Node, CoordHash> patch;
    std::unordered_map<Coord, char, CoordHash> labels;
    std::vector<Motif> motifs;
    int rounds = 0;
};

struct RectangleCycle {
    std::array<Coord, 4> corners{};
    std::array<std::uint64_t, 4> norms{};
    std::array<std::string, 2> vectors{};
    double area = 0.0;
    std::uint32_t family_mask = 0;
};

struct RectangleCycleProbe {
    std::vector<RectangleCycle> cycles;
    int count = 0;
    double area = 0.0;
    double max_area = 0.0;
    std::uint32_t family_mask = 0;
};

struct Profile {
    double enumerate_ms = 0.0;
    double patch_ms = 0.0;
    double motif_ms = 0.0;
    double wall_pair_ms = 0.0;
    double seed_ms = 0.0;
    double static_wall_ms = 0.0;
    double fixed_loop_ms = 0.0;
    double same_norm_ms = 0.0;
    double motif_wall_ms = 0.0;
    double atom_witness_ms = 0.0;
    double primitive_split_ms = 0.0;
    std::uint64_t classify_calls = 0;
    std::uint64_t motifs = 0;
    std::uint64_t wall_pairs = 0;
    std::uint64_t motif_pair_checks = 0;
    std::uint64_t wall_marks = 0;
    std::uint64_t motif_defect_marks = 0;
    std::uint64_t fixed_rounds = 0;
    std::uint64_t seed_marks = 0;
    std::uint64_t same_norm_marks = 0;
    std::uint64_t fiber_defect_marks = 0;
    std::uint64_t primitive_atom_marks = 0;
    std::uint64_t witness_atom_marks = 0;

    void add(const Profile& other) {
        enumerate_ms += other.enumerate_ms;
        patch_ms += other.patch_ms;
        motif_ms += other.motif_ms;
        wall_pair_ms += other.wall_pair_ms;
        seed_ms += other.seed_ms;
        static_wall_ms += other.static_wall_ms;
        fixed_loop_ms += other.fixed_loop_ms;
        same_norm_ms += other.same_norm_ms;
        motif_wall_ms += other.motif_wall_ms;
        atom_witness_ms += other.atom_witness_ms;
        primitive_split_ms += other.primitive_split_ms;
        classify_calls += other.classify_calls;
        motifs += other.motifs;
        wall_pairs += other.wall_pairs;
        motif_pair_checks += other.motif_pair_checks;
        wall_marks += other.wall_marks;
        motif_defect_marks += other.motif_defect_marks;
        fixed_rounds += other.fixed_rounds;
        seed_marks += other.seed_marks;
        same_norm_marks += other.same_norm_marks;
        fiber_defect_marks += other.fiber_defect_marks;
        primitive_atom_marks += other.primitive_atom_marks;
        witness_atom_marks += other.witness_atom_marks;
    }
};

struct TargetResult {
    std::uint64_t target = 0;
    int radius = 0;
    int offset = 0;
    int reps = 0;
    int a_count = 0;
    int d_count = 0;
    int u_count = 0;
    int wrong = 0;
    bool missing = false;
    int atom_branch_checked = 0;
    int atom_branch_success = 0;
    int atom_branch_failure = 0;
    int atom_branch_conflicts = 0;
    int atom_branch_cutoffs = 0;
    int defect_branch_checked = 0;
    int defect_branch_success = 0;
    int defect_branch_failure = 0;
    int defect_branch_conflicts = 0;
    int defect_branch_cutoffs = 0;
    int rectangle_cycle_count = 0;
    double rectangle_cycle_area = 0.0;
    double rectangle_cycle_max_area = 0.0;
    std::uint32_t rectangle_cycle_families = 0;
};

using Clock = std::chrono::steady_clock;

double elapsed_ms(Clock::time_point start, Clock::time_point end) {
    return std::chrono::duration<double, std::milli>(end - start).count();
}

int pos_mod(long long n, int m) {
    int r = static_cast<int>(n % m);
    return r < 0 ? r + m : r;
}

std::uint64_t isqrt_u64(std::uint64_t n) {
    auto r = static_cast<std::uint64_t>(std::sqrt(static_cast<long double>(n)));
    while ((__uint128_t)(r + 1) * (r + 1) <= n) ++r;
    while ((__uint128_t)r * r > n) --r;
    return r;
}

std::optional<Node> coord_to_node(const Coord& coord) {
    long long d0 = coord.d;
    long long s0 = coord.s;
    if ((s0 - d0) % 2 != 0 || (s0 + d0) % 2 != 0) return std::nullopt;
    long long aa = (s0 - d0) / 2;
    long long bb = (s0 + d0) / 2;
    if (aa <= 0 || bb < 0) return std::nullopt;

    bool odd_pair = (std::llabs(d0) % 2 == 1) && (std::llabs(s0) % 2 == 1);
    bool even_pair = (std::llabs(d0) % 2 == 0) && (std::llabs(s0) % 2 == 0);
    if (!odd_pair && !even_pair) return std::nullopt;

    std::uint64_t a = static_cast<std::uint64_t>(aa);
    std::uint64_t b = static_cast<std::uint64_t>(bb);
    __uint128_t n128 = (__uint128_t)a * a + (__uint128_t)b * b;
    if (n128 > std::numeric_limits<std::uint64_t>::max()) return std::nullopt;
    return Node{a, b, static_cast<std::uint64_t>(n128)};
}

Coord node_to_coord(std::uint64_t a, std::uint64_t b) {
    return Coord{static_cast<long long>(b) - static_cast<long long>(a),
                 static_cast<long long>(a + b)};
}

std::unordered_map<Coord, Node, CoordHash> enumerate_core(std::uint64_t start, std::uint64_t end) {
    std::unordered_map<Coord, Node, CoordHash> nodes;
    std::uint64_t max_a = isqrt_u64(end / 2);
    nodes.reserve(1024);
    std::uint64_t b_hi = isqrt_u64(end);
    std::uint64_t b_lo = isqrt_u64(start);
    if ((__uint128_t)b_lo * b_lo < start) ++b_lo;
    for (std::uint64_t a = 1; a <= max_a; ++a) {
        __uint128_t aa128 = (__uint128_t)a * a;
        if (aa128 > end) break;
        while (b_hi >= a && aa128 + (__uint128_t)b_hi * b_hi > end) --b_hi;
        if (b_hi < a) break;
        while (b_lo > a && aa128 + (__uint128_t)(b_lo - 1) * (b_lo - 1) >= start) --b_lo;
        std::uint64_t lo = std::max(a, b_lo);
        std::uint64_t hi = b_hi;
        for (std::uint64_t b = lo; b <= hi; ++b) {
            __uint128_t n128 = (__uint128_t)a * a + (__uint128_t)b * b;
            std::uint64_t n = static_cast<std::uint64_t>(n128);
            if (start <= n && n <= end) {
                Coord coord = node_to_coord(a, b);
                if (coord_to_node(coord).has_value()) nodes[coord] = Node{a, b, n};
                if (b != a) {
                    Coord swapped = node_to_coord(b, a);
                    if (coord_to_node(swapped).has_value()) nodes[swapped] = Node{b, a, n};
                }
            }
            if (b == std::numeric_limits<std::uint64_t>::max()) break;
        }
    }
    std::uint64_t axis = isqrt_u64(start);
    if ((__uint128_t)axis * axis < start) ++axis;
    while ((__uint128_t)axis * axis <= end) {
        std::uint64_t n = axis * axis;
        Coord coord = node_to_coord(axis, 0);
        if (coord_to_node(coord).has_value()) nodes[coord] = Node{axis, 0, n};
        ++axis;
    }
    return nodes;
}

std::optional<std::array<long long, 4>> graph_bounds(
    const std::unordered_map<Coord, Node, CoordHash>& core,
    int depth
) {
    if (core.empty()) return std::nullopt;
    long long min_d = std::numeric_limits<long long>::max();
    long long max_d = std::numeric_limits<long long>::min();
    long long min_s = std::numeric_limits<long long>::max();
    long long max_s = std::numeric_limits<long long>::min();
    for (const auto& [coord, node] : core) {
        min_d = std::min(min_d, coord.d);
        max_d = std::max(max_d, coord.d);
        min_s = std::min(min_s, coord.s);
        max_s = std::max(max_s, coord.s);
    }
    long long margin = GRAPH_MARGIN_STEP * (depth + 1);
    return std::array<long long, 4>{min_d - margin, max_d + margin, min_s - margin, max_s + margin};
}

void add_coord(
    const Coord& coord,
    std::unordered_map<Coord, Node, CoordHash>& nodes,
    const std::optional<std::array<long long, 4>>& bounds
) {
    if (nodes.find(coord) != nodes.end()) return;
    if (bounds) {
        const auto& b = *bounds;
        if (coord.d < b[0] || coord.d > b[1] || coord.s < b[2] || coord.s > b[3]) return;
    }
    auto node = coord_to_node(coord);
    if (node) nodes[coord] = *node;
}

std::unordered_map<Coord, Node, CoordHash> build_patch(
    const std::unordered_map<Coord, Node, CoordHash>& core,
    int depth
) {
    auto nodes = core;
    std::unordered_set<Coord, CoordHash> frontier;
    frontier.reserve(core.size());
    for (const auto& [coord, node] : core) frontier.insert(coord);
    auto bounds = graph_bounds(core, depth);

    for (int layer = 0; layer < depth; ++layer) {
        std::unordered_set<Coord, CoordHash> new_frontier;
        for (const auto& coord : frontier) {
            auto try_add = [&](const Coord& next) {
                auto before = nodes.size();
                add_coord(next, nodes, bounds);
                if (nodes.size() != before) new_frontier.insert(next);
            };
            for (const auto& dir : DIRS) {
                for (int step = -8; step <= 8; ++step) {
                    try_add(Coord{coord.d + 2LL * step * dir.dx, coord.s + 2LL * step * dir.dy});
                }
                for (int rho : PAIR_RADII) {
                    try_add(Coord{coord.d + 2LL * rho * dir.dx, coord.s + 2LL * rho * dir.dy});
                    try_add(Coord{coord.d - 2LL * rho * dir.dx, coord.s - 2LL * rho * dir.dy});
                }
            }
            for (int u : {-2, 0, 2}) {
                for (int v : {-2, 0, 2}) try_add(Coord{coord.d + u, coord.s + v});
            }
        }
        frontier.swap(new_frontier);
    }
    return nodes;
}

MotifData motif_candidates(
    const std::unordered_map<Coord, Node, CoordHash>& nodes,
    const std::unordered_set<Coord, CoordHash>& anchors,
    bool compute_gcd_walls,
    int motif_workers
) {
    std::vector<Coord> anchor_list(anchors.begin(), anchors.end());
    int workers = std::max(1, motif_workers);
    workers = std::min<int>(workers, static_cast<int>(std::max<std::size_t>(1, anchor_list.size())));

    auto build_range = [&](std::size_t begin, std::size_t end) {
        MotifData local;
        std::unordered_set<EdgeKey, EdgeKeyHash> seen;
        std::unordered_set<Coord, CoordHash> wall_defects;
        local.witness_motifs.reserve((end - begin) * 80);
        seen.reserve((end - begin) * 256);
        wall_defects.reserve((end - begin) * 32);

        auto add = [&](Family family, const std::array<Coord, 4>& edge, std::uint8_t len) {
            for (std::uint8_t i = 0; i < len; ++i) {
                const auto& c = edge[i];
                if (nodes.find(c) == nodes.end()) return;
            }
            EdgeKey key;
            key.len = len;
            for (std::uint8_t i = 0; i < len; ++i) key.coords[i] = edge[i];
            std::sort(key.coords.begin(), key.coords.begin() + len);
            if (seen.insert(key).second) {
                if (compute_gcd_walls) {
                    for (std::uint8_t i = 0; i < len; ++i) {
                        for (std::uint8_t j = i + 1; j < len; ++j) {
                            ++local.wall_pair_checks;
                            auto nx = nodes.at(edge[i]).n;
                            auto ny = nodes.at(edge[j]).n;
                            auto g = std::gcd(nx, ny);
                            if (g <= 1 || g >= std::min(nx, ny)) continue;
                            wall_defects.insert(edge[i]);
                            wall_defects.insert(edge[j]);
                        }
                    }
                }
                Motif motif;
                motif.family = family;
                motif.edge = edge;
                motif.len = len;
                local.witness_motifs.push_back(motif);
            }
        };

        auto add4 = [&](Family family, Coord a, Coord b, Coord c, Coord d) {
            add(family, std::array<Coord, 4>{a, b, c, d}, 4);
        };
        const auto& templates = fixed_motif_templates();

        for (std::size_t index = begin; index < end; ++index) {
            const auto& origin = anchor_list[index];
            long long d0 = origin.d;
            long long s0 = origin.s;

            for (long long u : {d0 - 1, d0 + 1}) {
                if (u % 10 != 0) continue;
                for (long long v : {s0 - 1, s0 + 1}) {
                    if (v % 10 != 0) continue;
                    add4(Family::SQUARE, Coord{u - 1, v - 1}, Coord{u + 1, v - 1}, Coord{u + 1, v + 1}, Coord{u - 1, v + 1});
                }
            }

            if (pos_mod(s0, 10) == 5) {
                for (long long c : {d0 - 3, d0 - 1, d0 + 1, d0 + 3}) {
                    if (c % 10 == 0) add4(Family::H, Coord{c - 3, s0}, Coord{c - 1, s0}, Coord{c + 1, s0}, Coord{c + 3, s0});
                }
            }
            if (pos_mod(d0, 10) == 5) {
                for (long long c : {s0 - 3, s0 - 1, s0 + 1, s0 + 3}) {
                    if (c % 10 == 0) add4(Family::V, Coord{d0, c - 3}, Coord{d0, c - 1}, Coord{d0, c + 1}, Coord{d0, c + 3});
                }
            }

            for (const auto& templ : templates) {
                std::array<Coord, 4> edge{};
                for (std::uint8_t i = 0; i < templ.len; ++i) {
                    edge[i] = Coord{d0 + templ.offsets[i].d, s0 + templ.offsets[i].s};
                }
                add(templ.family, edge, templ.len);
            }

        }
        local.wall_defects.assign(wall_defects.begin(), wall_defects.end());
        return local;
    };

    std::vector<MotifData> partials(workers);
    if (workers == 1) {
        return build_range(0, anchor_list.size());
    } else {
        std::vector<std::thread> threads;
        threads.reserve(workers);
        for (int worker = 0; worker < workers; ++worker) {
            std::size_t begin = anchor_list.size() * static_cast<std::size_t>(worker) / workers;
            std::size_t end = anchor_list.size() * static_cast<std::size_t>(worker + 1) / workers;
            threads.emplace_back([&, worker, begin, end] {
                partials[worker] = build_range(begin, end);
            });
        }
        for (auto& thread : threads) thread.join();
    }

    MotifData merged;
    std::unordered_set<EdgeKey, EdgeKeyHash> global_seen;
    std::unordered_set<Coord, CoordHash> global_walls;
    for (const auto& partial : partials) {
        merged.wall_pair_checks += partial.wall_pair_checks;
        for (const auto& coord : partial.wall_defects) global_walls.insert(coord);
        for (const auto& motif : partial.witness_motifs) {
            EdgeKey key;
            key.len = motif.len;
            for (std::uint8_t i = 0; i < motif.len; ++i) key.coords[i] = motif.edge[i];
            std::sort(key.coords.begin(), key.coords.begin() + motif.len);
            if (global_seen.insert(key).second) merged.witness_motifs.push_back(motif);
        }
    }
    merged.wall_defects.assign(global_walls.begin(), global_walls.end());
    return merged;
}

std::optional<std::string> initial_defect_reason(const Node& node) {
    if (node.n % 2 == 0) return std::string("ramified-2 defect seed");
    if (node.n % 5 == 0) return std::string("split-5 defect seed");
    return std::nullopt;
}

bool primitive_node(const Coord& coord) {
    auto node = coord_to_node(coord);
    if (!node) return false;
    return std::gcd(node->a, node->b) == 1;
}

struct SupportIndex {
    std::unordered_map<Coord, std::vector<const Motif*>, CoordHash> incident;
};

struct SupportTreeLimits {
    int max_depth = 24;
    int max_calls = 200000;
    int max_candidates_per_node = 64;
};

struct SupportTreeStats {
    int calls = 0;
    int cutoffs = 0;
};

char label_from_map(
    const std::unordered_map<Coord, char, CoordHash>& labels,
    const Coord& coord
);

bool mark_label_in_context(
    std::unordered_map<Coord, char, CoordHash>& labels,
    const Coord& coord,
    char label
);

bool prove_atom_support_tree(
    const Coord& coord,
    const SupportIndex& index,
    std::unordered_map<Coord, char, CoordHash>& labels,
    std::unordered_set<Coord, CoordHash>& active,
    const Motif* parent_motif,
    const Coord* parent_coord,
    const Coord& root_coord,
    int min_closure_radius,
    bool& reached_closure_radius,
    const SupportTreeLimits& limits,
    SupportTreeStats& stats,
    int depth
);

ClassifyResult classify(
    std::uint64_t start,
    std::uint64_t width,
    int patch_depth,
    bool optimized = true,
    bool use_gcd_walls = false,
    int motif_workers = 1,
    bool use_core_enumeration = true,
    bool use_fiber_defect_closure = false,
    bool use_primitive_split_closure = false,
    bool use_conjunction_search = false,
    Profile* profile_out = nullptr
) {
    Profile local_profile;
    local_profile.classify_calls = 1;

    std::uint64_t end = start + width - 1;
    auto t0 = Clock::now();
    std::unordered_map<Coord, Node, CoordHash> core;
    if (use_core_enumeration) core = enumerate_core(start, end);
    auto t1 = Clock::now();
    auto patch = build_patch(core, patch_depth);
    auto t2 = Clock::now();
    std::unordered_set<Coord, CoordHash> anchors;
    anchors.reserve(core.size());
    for (const auto& [coord, node] : core) anchors.insert(coord);
    auto motif_data = motif_candidates(patch, anchors, use_gcd_walls, motif_workers);
    auto t3 = Clock::now();
    local_profile.enumerate_ms += elapsed_ms(t0, t1);
    local_profile.patch_ms += elapsed_ms(t1, t2);
    local_profile.motif_ms += elapsed_ms(t2, t3);
    local_profile.motifs += motif_data.witness_motifs.size();
    local_profile.wall_pairs += motif_data.wall_pair_checks;
    local_profile.motif_pair_checks += motif_data.wall_pair_checks;

    std::unordered_map<Coord, char, CoordHash> labels;
    labels.reserve(patch.size());
    std::unordered_map<std::uint64_t, std::vector<Coord>> by_norm;
    std::unordered_map<std::uint64_t, std::vector<Coord>> core_by_norm;
    for (const auto& [coord, node] : patch) by_norm[node.n].push_back(coord);
    for (const auto& [coord, node] : core) core_by_norm[node.n].push_back(coord);

    auto mark_defect = [&](const Coord& coord) -> bool {
        auto it = labels.find(coord);
        if (it != labels.end() && it->second == D_LABEL) return false;
        labels[coord] = D_LABEL;
        return true;
    };
    auto mark_atom = [&](const Coord& coord) -> bool {
        if (labels.find(coord) != labels.end()) return false;
        labels[coord] = A_LABEL;
        return true;
    };
    auto get_label = [&](const Coord& coord) -> char {
        auto it = labels.find(coord);
        return it == labels.end() ? U_LABEL : it->second;
    };
    auto core_complete = [&]() -> bool {
        for (const auto& [coord, node] : core) {
            if (get_label(coord) == U_LABEL) return false;
        }
        return true;
    };

    auto seed_start = Clock::now();
    for (const auto& [coord, node] : patch) {
        if (initial_defect_reason(node) && mark_defect(coord)) ++local_profile.seed_marks;
    }
    local_profile.seed_ms += elapsed_ms(seed_start, Clock::now());

    auto apply_motif_wall = [&]() -> bool {
        bool changed = false;
        for (const auto& coord : motif_data.wall_defects) {
            if (mark_defect(coord)) {
                changed = true;
                ++local_profile.wall_marks;
            }
        }
        return changed;
    };

    if (optimized && use_gcd_walls) {
        auto wall_start = Clock::now();
        apply_motif_wall();
        local_profile.static_wall_ms += elapsed_ms(wall_start, Clock::now());
    }

    int rounds = 0;
    auto fixed_start = Clock::now();
    while (true) {
        bool changed = false;
        auto same_norm_start = Clock::now();
        for (const auto& [n, fiber] : core_by_norm) {
            bool has_defect = false;
            for (const auto& coord : fiber) {
                if (get_label(coord) == D_LABEL) {
                    has_defect = true;
                    break;
                }
            }
            if (has_defect) {
                for (const auto& coord : fiber) {
                    if (mark_defect(coord)) {
                        changed = true;
                        ++local_profile.same_norm_marks;
                    }
                }
            } else if (use_fiber_defect_closure && fiber.size() > 2) {
                for (const auto& coord : fiber) {
                    if (mark_defect(coord)) {
                        changed = true;
                        ++local_profile.fiber_defect_marks;
                    }
                }
            }
        }

        std::unordered_set<std::uint64_t> defect_norms;
        for (const auto& [coord, label] : labels) {
            if (label == D_LABEL) defect_norms.insert(patch[coord].n);
        }
        for (auto n : defect_norms) {
            auto it = by_norm.find(n);
            if (it == by_norm.end()) continue;
            for (const auto& coord : it->second) {
                if (mark_defect(coord)) {
                    changed = true;
                    ++local_profile.same_norm_marks;
                }
            }
        }
        local_profile.same_norm_ms += elapsed_ms(same_norm_start, Clock::now());

        if (!optimized && use_gcd_walls) {
            auto motif_wall_start = Clock::now();
            changed = apply_motif_wall() || changed;
            local_profile.motif_wall_ms += elapsed_ms(motif_wall_start, Clock::now());
        }

        auto primitive_start = Clock::now();
        if (use_primitive_split_closure) {
            for (const auto& [n, fiber] : core_by_norm) {
                if (fiber.size() != 2) continue;
                bool any_defect = false;
                bool all_primitive = true;
                for (const auto& coord : fiber) {
                    any_defect = any_defect || get_label(coord) == D_LABEL;
                    all_primitive = all_primitive && primitive_node(coord);
                }
                if (any_defect || !all_primitive) continue;
                for (const auto& coord : fiber) {
                    if (mark_atom(coord)) {
                        changed = true;
                        ++local_profile.primitive_atom_marks;
                    }
                }
            }
        }
        local_profile.primitive_split_ms += elapsed_ms(primitive_start, Clock::now());

        if (core_complete()) {
            ++rounds;
            break;
        }

        auto atom_start = Clock::now();
        if (use_conjunction_search) {
            // The AND/OR support tree is target-specific.  It is applied in
            // classify_target() after the range field is built, not to every
            // unresolved node in the range.
        } else {
            // Motif rows are conditional supports.  Without the explicit
            // conjunction/assumption pass enabled, they are diagnostic only.
        }
        local_profile.atom_witness_ms += elapsed_ms(atom_start, Clock::now());

        ++rounds;
        if (!changed || core_complete()) break;
    }
    local_profile.fixed_loop_ms += elapsed_ms(fixed_start, Clock::now());
    local_profile.fixed_rounds += rounds;

    std::unordered_map<Coord, char, CoordHash> final_labels;
    final_labels.reserve(patch.size());
    for (const auto& [coord, node] : patch) final_labels[coord] = get_label(coord);
    if (profile_out != nullptr) profile_out->add(local_profile);
    return ClassifyResult{
        start,
        end,
        std::move(core),
        std::move(patch),
        std::move(final_labels),
        std::move(motif_data.witness_motifs),
        rounds
    };
}

std::uint64_t mod_pow_u64(std::uint64_t a, std::uint64_t d, std::uint64_t mod) {
    std::uint64_t result = 1;
    while (d > 0) {
        if (d & 1) result = static_cast<std::uint64_t>((__uint128_t)result * a % mod);
        a = static_cast<std::uint64_t>((__uint128_t)a * a % mod);
        d >>= 1;
    }
    return result;
}

bool is_probable_prime(std::uint64_t n) {
    if (n < 2) return false;
    static const std::uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (auto p : small) {
        if (n % p == 0) return n == p;
    }
    std::uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        ++s;
        d >>= 1;
    }
    static const std::uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17};
    for (auto a : bases) {
        if (a >= n) continue;
        auto x = mod_pow_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool witness = true;
        for (int r = 1; r < s; ++r) {
            x = static_cast<std::uint64_t>((__uint128_t)x * x % n);
            if (x == n - 1) {
                witness = false;
                break;
            }
        }
        if (witness) return false;
    }
    return true;
}

char truth_label(const Node& node) {
    if (node.n == 2) return A_LABEL;
    if (node.b == 0) {
        return (node.a % 4 == 3 && is_probable_prime(node.a)) ? A_LABEL : D_LABEL;
    }
    return (node.n % 4 == 1 && is_probable_prime(node.n)) ? A_LABEL : D_LABEL;
}

char label_at(const ClassifyResult& result, const Coord& coord) {
    auto it = result.labels.find(coord);
    return it == result.labels.end() ? U_LABEL : it->second;
}

RectangleCycleProbe rectangle_cycle_probe(
    const Coord& target_coord,
    const ClassifyResult& result,
    int max_cycles = 64
) {
    RectangleCycleProbe probe;
    if (result.patch.find(target_coord) == result.patch.end()) return probe;

    auto compatible = [&](const Coord& coord) -> bool {
        if (result.patch.find(coord) == result.patch.end()) return false;
        return coord == target_coord || label_at(result, coord) != D_LABEL;
    };

    std::set<std::array<Coord, 4>> seen;
    const auto& steps = support_step_vectors();
    for (std::size_t i = 0; i < steps.size(); ++i) {
        const auto& u = steps[i];
        for (std::size_t j = i + 1; j < steps.size(); ++j) {
            const auto& v = steps[j];
            long long det = u.delta.d * v.delta.s - u.delta.s * v.delta.d;
            if (det == 0) continue;
            long long dot = u.delta.d * v.delta.d + u.delta.s * v.delta.s;
            if (dot != 0) continue;
            std::array<Coord, 4> corners{
                target_coord,
                Coord{target_coord.d + u.delta.d, target_coord.s + u.delta.s},
                Coord{target_coord.d + u.delta.d + v.delta.d, target_coord.s + u.delta.s + v.delta.s},
                Coord{target_coord.d + v.delta.d, target_coord.s + v.delta.s},
            };
            std::set<Coord> unique_corners(corners.begin(), corners.end());
            if (unique_corners.size() != 4) continue;
            bool ok = true;
            for (const auto& corner : corners) {
                if (!compatible(corner)) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            auto key = corners;
            std::sort(key.begin(), key.end());
            if (!seen.insert(key).second) continue;

            RectangleCycle cycle;
            cycle.corners = corners;
            cycle.vectors = {u.name, v.name};
            cycle.area = static_cast<double>(std::llabs(det)) / 4.0;
            cycle.family_mask = family_bit(u.family) | family_bit(v.family);
            for (std::size_t k = 0; k < corners.size(); ++k) {
                cycle.norms[k] = result.patch.at(corners[k]).n;
            }
            probe.family_mask |= cycle.family_mask;
            probe.cycles.push_back(std::move(cycle));
        }
    }
    std::sort(probe.cycles.begin(), probe.cycles.end(), [](const RectangleCycle& lhs, const RectangleCycle& rhs) {
        if (lhs.area != rhs.area) return lhs.area > rhs.area;
        if (lhs.vectors[0] != rhs.vectors[0]) return lhs.vectors[0] < rhs.vectors[0];
        return lhs.vectors[1] < rhs.vectors[1];
    });
    if (max_cycles > 0 && static_cast<int>(probe.cycles.size()) > max_cycles) {
        probe.cycles.resize(static_cast<std::size_t>(max_cycles));
    }
    probe.count = static_cast<int>(probe.cycles.size());
    for (const auto& cycle : probe.cycles) {
        probe.area += cycle.area;
        probe.max_area = std::max(probe.max_area, cycle.area);
    }
    return probe;
}

struct LedgerState {
    std::uint32_t touched = 0;
    std::uint32_t excluded = 0;
    int motifs = 0;
    int excluded_motifs = 0;
};

std::vector<std::uint32_t> allowed_defect_masks(const Motif& motif, const ClassifyResult& result) {
    std::vector<std::uint32_t> allowed;
    std::uint32_t max_mask = 1u << motif.len;
    int defect_capacity = static_cast<int>(motif.len) - 1;
    for (std::uint32_t mask = 0; mask < max_mask; ++mask) {
        int defects = std::popcount(mask);
        if (defects > defect_capacity) continue;
        bool ok = true;
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            char label = label_at(result, motif.edge[i]);
            bool defect_here = (mask & (1u << i)) != 0;
            if (label == D_LABEL && !defect_here) {
                ok = false;
                break;
            }
            if (label == A_LABEL && defect_here) {
                ok = false;
                break;
            }
        }
        if (ok) allowed.push_back(mask);
    }
    return allowed;
}

std::string assignment_string(std::uint32_t mask, std::uint8_t len) {
    std::string out;
    out.reserve(len);
    for (std::uint8_t i = 0; i < len; ++i) {
        out += ((mask & (1u << i)) != 0) ? D_LABEL : A_LABEL;
    }
    return out;
}

struct ComboDomain {
    bool seen = false;
    bool can_atom = true;
    bool can_defect = true;
    int motif_count = 0;
    int combo_count = 0;
    int impossible_count = 0;
};

std::unordered_map<Coord, ComboDomain, CoordHash> compute_combo_domains(
    const ClassifyResult& result
) {
    std::unordered_map<Coord, ComboDomain, CoordHash> domains;
    for (const auto& motif : result.motifs) {
        auto allowed = allowed_defect_masks(motif, result);
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            const auto& coord = motif.edge[i];
            auto& domain = domains[coord];
            bool motif_can_atom = false;
            bool motif_can_defect = false;
            if (allowed.empty()) {
                ++domain.impossible_count;
            } else {
                for (auto mask : allowed) {
                    bool defect_here = (mask & (1u << i)) != 0;
                    motif_can_defect = motif_can_defect || defect_here;
                    motif_can_atom = motif_can_atom || !defect_here;
                }
            }
            if (!domain.seen) {
                domain.can_atom = motif_can_atom;
                domain.can_defect = motif_can_defect;
                domain.seen = true;
            } else {
                domain.can_atom = domain.can_atom && motif_can_atom;
                domain.can_defect = domain.can_defect && motif_can_defect;
            }
            ++domain.motif_count;
            domain.combo_count += static_cast<int>(allowed.size());
        }
    }
    return domains;
}

std::string combo_domain_string(const ComboDomain& domain, char label) {
    if (label == A_LABEL) return "A";
    if (label == D_LABEL) return "D";
    if (!domain.seen) return "AD?";
    if (domain.can_atom && domain.can_defect) return "AD";
    if (domain.can_atom) return "A";
    if (domain.can_defect) return "D";
    return "none";
}

SupportIndex build_support_index(const ClassifyResult& result) {
    SupportIndex index;
    for (const auto& motif : result.motifs) {
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            index.incident[motif.edge[i]].push_back(&motif);
        }
    }
    return index;
}

char label_from_map(
    const std::unordered_map<Coord, char, CoordHash>& labels,
    const Coord& coord
) {
    auto it = labels.find(coord);
    return it == labels.end() ? U_LABEL : it->second;
}

bool support_possible_under(
    const Motif& motif,
    const Coord& candidate,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    if (label_from_map(labels, candidate) == A_LABEL) return false;
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        const auto& other = motif.edge[i];
        if (other == candidate) continue;
        if (label_from_map(labels, other) == D_LABEL) return false;
    }
    return true;
}

bool atom_support_possible_under(
    const Motif& motif,
    const Coord& candidate,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    if (label_from_map(labels, candidate) == D_LABEL) return false;
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        const auto& other = motif.edge[i];
        if (other == candidate) continue;
        if (label_from_map(labels, other) == D_LABEL) return false;
    }
    return true;
}

std::vector<const Motif*> support_motifs_under(
    const SupportIndex& index,
    const Coord& coord,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    std::vector<const Motif*> supports;
    auto it = index.incident.find(coord);
    if (it == index.incident.end()) return supports;
    for (const auto* motif : it->second) {
        if (support_possible_under(*motif, coord, labels)) supports.push_back(motif);
    }
    return supports;
}

std::vector<const Motif*> atom_support_motifs_under(
    const SupportIndex& index,
    const Coord& coord,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    std::vector<const Motif*> supports;
    auto it = index.incident.find(coord);
    if (it == index.incident.end()) return supports;
    for (const auto* motif : it->second) {
        if (atom_support_possible_under(*motif, coord, labels)) supports.push_back(motif);
    }
    return supports;
}

struct AssumptionProbe {
    char assumption = U_LABEL;
    int rounds = 0;
    int assumed = 0;
    int conflicts = 0;
    int unsupported_defects = 0;
    int unsupported_atoms = 0;
    int forced_atoms = 0;
    int support_tree_checked = 0;
    int support_tree_success = 0;
    int support_tree_failure = 0;
    int support_tree_calls = 0;
    int support_tree_cutoffs = 0;
    int final_atoms = 0;
    int final_defects = 0;
    int final_unresolved = 0;
};

bool mark_label_in_context(
    std::unordered_map<Coord, char, CoordHash>& labels,
    const Coord& coord,
    char label
) {
    char old = label_from_map(labels, coord);
    if (old == label) return true;
    if (old != U_LABEL && old != label) return false;
    labels[coord] = label;
    return true;
}

int lattice_radius_from(const Coord& center, const Coord& coord) {
    long long dd = std::llabs(coord.d - center.d);
    long long ds = std::llabs(coord.s - center.s);
    return static_cast<int>(std::max(dd, ds) / 2);
}

bool motif_can_support_atom_context(
    const Motif& motif,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        if (label_from_map(labels, motif.edge[i]) == D_LABEL) return false;
    }
    return true;
}

bool atom_has_conditional_support(
    const Coord& coord,
    const SupportIndex& index,
    const std::unordered_map<Coord, char, CoordHash>& labels,
    const std::unordered_set<Coord, CoordHash>& active,
    const Motif* excluded_motif,
    const Coord* immediate_parent
) {
    if (label_from_map(labels, coord) == D_LABEL) return false;
    if (active.find(coord) != active.end()) {
        return immediate_parent == nullptr || !(coord == *immediate_parent);
    }
    auto incident = index.incident.find(coord);
    if (incident == index.incident.end()) return false;
    for (const auto* motif : incident->second) {
        if (motif == excluded_motif) continue;
        if (motif_can_support_atom_context(*motif, labels)) return true;
    }
    return false;
}

bool motif_conditionally_possible(
    const Motif& motif,
    const Coord& owner,
    const SupportIndex& index,
    const std::unordered_map<Coord, char, CoordHash>& labels,
    const std::unordered_set<Coord, CoordHash>& active,
    const Coord* immediate_parent
) {
    if (!motif_can_support_atom_context(motif, labels)) return false;

    auto branch_labels = labels;
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        if (!mark_label_in_context(branch_labels, motif.edge[i], A_LABEL)) return false;
    }

    bool has_nontrivial_continuation = false;
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        const auto& required = motif.edge[i];
        if (required == owner) continue;
        if (immediate_parent != nullptr && required == *immediate_parent &&
            active.find(required) != active.end()) {
            continue;
        }
        if (!atom_has_conditional_support(required, index, branch_labels, active, &motif, immediate_parent)) return false;
        has_nontrivial_continuation = true;
    }
    return has_nontrivial_continuation;
}

bool reassess_dependency_tree(
    const SupportIndex& index,
    std::unordered_map<Coord, char, CoordHash>& labels,
    std::vector<Coord>& obligations,
    const std::unordered_set<Coord, CoordHash>& active,
    const Coord* immediate_parent,
    const SupportTreeLimits& limits,
    SupportTreeStats& stats
) {
    std::unordered_set<Coord, CoordHash> obligation_set(obligations.begin(), obligations.end());
    int passes = 0;
    while (true) {
        if (++passes > limits.max_depth) {
            ++stats.cutoffs;
            return false;
        }
        bool changed = false;
        for (std::size_t idx = 0; idx < obligations.size(); ++idx) {
            const auto& coord = obligations[idx];
            if (label_from_map(labels, coord) == D_LABEL) return false;
            if (active.find(coord) != active.end()) continue;

            auto incident = index.incident.find(coord);
            if (incident == index.incident.end()) return false;

            std::vector<const Motif*> candidates;
            for (const auto* motif : incident->second) {
                if (motif_conditionally_possible(*motif, coord, index, labels, active, immediate_parent)) {
                    candidates.push_back(motif);
                }
            }
            if (candidates.empty()) return false;
            if (candidates.size() != 1) continue;

            const auto* forced = candidates.front();
            for (std::uint8_t i = 0; i < forced->len; ++i) {
                const auto& required = forced->edge[i];
                if (!mark_label_in_context(labels, required, A_LABEL)) return false;
                if (obligation_set.insert(required).second) {
                    obligations.push_back(required);
                    changed = true;
                }
            }
        }
        if (!changed) return true;
    }
}

bool prove_atom_support_tree(
    const Coord& coord,
    const SupportIndex& index,
    std::unordered_map<Coord, char, CoordHash>& labels,
    std::unordered_set<Coord, CoordHash>& active,
    const Motif* parent_motif,
    const Coord* parent_coord,
    const Coord& root_coord,
    int min_closure_radius,
    bool& reached_closure_radius,
    const SupportTreeLimits& limits,
    SupportTreeStats& stats,
    int depth
) {
    ++stats.calls;
    if (stats.calls > limits.max_calls || depth > limits.max_depth) {
        ++stats.cutoffs;
        return false;
    }
    char label = label_from_map(labels, coord);
    if (label == D_LABEL) return false;
    if (active.find(coord) != active.end()) {
        return parent_coord == nullptr || !(coord == *parent_coord);
    }
    if (!mark_label_in_context(labels, coord, A_LABEL)) return false;
    if (depth > 0 && lattice_radius_from(root_coord, coord) >= min_closure_radius) {
        reached_closure_radius = true;
    }

    std::vector<Coord> obligations{coord};
    if (!reassess_dependency_tree(index, labels, obligations, active, parent_coord, limits, stats)) {
        return false;
    }

    auto incident = index.incident.find(coord);
    if (incident == index.incident.end()) return false;

    std::vector<const Motif*> candidates;
    candidates.reserve(incident->second.size());
    for (const auto* motif : incident->second) {
        if (motif == parent_motif) continue;
        if (parent_motif != nullptr &&
            motif->family == parent_motif->family &&
            motif->len == parent_motif->len) {
            continue;
        }
        if (motif_conditionally_possible(*motif, coord, index, labels, active, parent_coord)) {
            candidates.push_back(motif);
        }
    }
    auto motif_reach = [&](const Motif* motif) {
        int reach = 0;
        for (std::uint8_t i = 0; i < motif->len; ++i) {
            reach = std::max(reach, lattice_radius_from(root_coord, motif->edge[i]));
        }
        return reach;
    };
    std::sort(candidates.begin(), candidates.end(), [&](const Motif* lhs, const Motif* rhs) {
        int lhs_reach = motif_reach(lhs);
        int rhs_reach = motif_reach(rhs);
        if (lhs_reach != rhs_reach) return lhs_reach > rhs_reach;
        if (lhs->len != rhs->len) return lhs->len < rhs->len;
        if (lhs->family != rhs->family) return static_cast<int>(lhs->family) < static_cast<int>(rhs->family);
        if (lhs->edge[0].d != rhs->edge[0].d) return lhs->edge[0].d < rhs->edge[0].d;
        return lhs->edge[0].s < rhs->edge[0].s;
    });
    if (static_cast<int>(candidates.size()) > limits.max_candidates_per_node) {
        ++stats.cutoffs;
        candidates.resize(static_cast<std::size_t>(limits.max_candidates_per_node));
    }
    if (candidates.empty()) return false;

    active.insert(coord);
    bool found_short_closure = false;
    std::unordered_map<Coord, char, CoordHash> short_closure_labels;
    for (const auto* motif : candidates) {
        auto branch_labels = labels;
        bool branch_reached_radius = reached_closure_radius;
        bool ok = true;
        for (std::uint8_t i = 0; i < motif->len; ++i) {
            if (!mark_label_in_context(branch_labels, motif->edge[i], A_LABEL)) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        std::vector<Coord> branch_obligations;
        branch_obligations.reserve(motif->len);
        for (std::uint8_t i = 0; i < motif->len; ++i) branch_obligations.push_back(motif->edge[i]);
        if (!reassess_dependency_tree(index, branch_labels, branch_obligations, active, parent_coord, limits, stats)) continue;
        for (const auto& required : branch_obligations) {
            if (required == coord) continue;
            if (active.find(required) != active.end()) continue;
            if (!prove_atom_support_tree(
                    required,
                    index,
                    branch_labels,
                    active,
                    motif,
                    &coord,
                    root_coord,
                    min_closure_radius,
                    branch_reached_radius,
                    limits,
                    stats,
                    depth + 1
                )) {
                ok = false;
                break;
            }
        }
        if (ok) {
            if (!branch_reached_radius) {
                if (!found_short_closure) short_closure_labels = branch_labels;
                found_short_closure = true;
                continue;
            }
            labels.swap(branch_labels);
            reached_closure_radius = branch_reached_radius;
            active.erase(coord);
            return true;
        }
    }
    if (found_short_closure) {
        labels.swap(short_closure_labels);
        active.erase(coord);
        return true;
    }
    active.erase(coord);
    return false;
}

bool prove_defect_support_tree(
    const Coord& coord,
    const SupportIndex& index,
    std::unordered_map<Coord, char, CoordHash>& labels,
    const SupportTreeLimits& limits,
    SupportTreeStats& stats,
    int depth
) {
    ++stats.calls;
    if (stats.calls > limits.max_calls || depth > limits.max_depth) {
        ++stats.cutoffs;
        return false;
    }
    char label = label_from_map(labels, coord);
    if (label == A_LABEL) return false;
    if (!mark_label_in_context(labels, coord, D_LABEL)) return false;

    auto incident = index.incident.find(coord);
    if (incident == index.incident.end()) return false;

    std::vector<const Motif*> candidates;
    candidates.reserve(incident->second.size());
    for (const auto* motif : incident->second) {
        bool ok = true;
        for (std::uint8_t i = 0; i < motif->len; ++i) {
            const auto& other = motif->edge[i];
            if (other == coord) continue;
            if (label_from_map(labels, other) == D_LABEL) {
                ok = false;
                break;
            }
        }
        if (ok) candidates.push_back(motif);
    }
    std::sort(candidates.begin(), candidates.end(), [](const Motif* lhs, const Motif* rhs) {
        if (lhs->len != rhs->len) return lhs->len < rhs->len;
        if (lhs->family != rhs->family) return static_cast<int>(lhs->family) < static_cast<int>(rhs->family);
        if (lhs->edge[0].d != rhs->edge[0].d) return lhs->edge[0].d < rhs->edge[0].d;
        return lhs->edge[0].s < rhs->edge[0].s;
    });
    if (static_cast<int>(candidates.size()) > limits.max_candidates_per_node) {
        ++stats.cutoffs;
        candidates.resize(static_cast<std::size_t>(limits.max_candidates_per_node));
    }
    if (candidates.empty()) return false;

    for (const auto* motif : candidates) {
        auto branch_labels = labels;
        bool ok = true;
        if (!mark_label_in_context(branch_labels, coord, D_LABEL)) ok = false;
        std::vector<Coord> obligations;
        obligations.reserve(motif->len);
        if (ok) {
            for (std::uint8_t i = 0; i < motif->len; ++i) {
                const auto& required = motif->edge[i];
                if (required == coord) continue;
                if (!mark_label_in_context(branch_labels, required, A_LABEL)) {
                    ok = false;
                    break;
                }
                obligations.push_back(required);
            }
        }
        if (!ok) continue;

        std::unordered_set<Coord, CoordHash> active;
        if (!reassess_dependency_tree(index, branch_labels, obligations, active, nullptr, limits, stats)) continue;
        for (const auto& required : obligations) {
            bool reached_radius = false;
            if (!prove_atom_support_tree(
                    required,
                    index,
                    branch_labels,
                    active,
                    nullptr,
                    nullptr,
                    required,
                    COMPACT_CELL_RADIUS,
                    reached_radius,
                    limits,
                    stats,
                    depth + 1
                ) || !reached_radius) {
                ok = false;
                break;
            }
        }
        if (ok) {
            labels.swap(branch_labels);
            return true;
        }
    }
    return false;
}

struct CycleCandidate {
    const Motif* motif = nullptr;
    Coord next{};
    int radius = 0;
};

bool motif_edges_possible(
    const Motif& motif,
    const std::unordered_map<Coord, char, CoordHash>& labels
) {
    for (std::uint8_t i = 0; i < motif.len; ++i) {
        if (label_from_map(labels, motif.edge[i]) == D_LABEL) return false;
    }
    return true;
}

bool field_cycle_dfs(
    const Coord& root,
    const Coord& current,
    const SupportIndex& index,
    std::unordered_map<Coord, char, CoordHash>& labels,
    std::unordered_set<Coord, CoordHash>& active,
    const Motif* parent_motif,
    Family parent_family,
    std::uint8_t parent_len,
    int min_radius,
    bool reached_radius,
    std::uint32_t& closure_families,
    const SupportTreeLimits& limits,
    SupportTreeStats& stats,
    int depth
) {
    ++stats.calls;
    if (stats.calls > limits.max_calls || depth > limits.max_depth) {
        ++stats.cutoffs;
        return false;
    }
    if (label_from_map(labels, current) == D_LABEL) return false;
    if (!mark_label_in_context(labels, current, A_LABEL)) return false;

    int current_radius = lattice_radius_from(root, current);
    bool now_reached = reached_radius || (depth > 0 && current_radius >= min_radius);

    auto incident = index.incident.find(current);
    if (incident == index.incident.end()) return false;

    active.insert(current);
    std::vector<CycleCandidate> candidates;
    for (const auto* motif : incident->second) {
        if (motif == parent_motif) continue;
        if (depth > 0 && motif->family == parent_family && motif->len == parent_len) continue;
        if (!motif_edges_possible(*motif, labels)) continue;

        if (now_reached && depth > 1) {
            bool returns_to_branch = false;
            for (std::uint8_t i = 0; i < motif->len; ++i) {
                const auto& p = motif->edge[i];
                if (p == current) continue;
                if (active.find(p) != active.end()) {
                    returns_to_branch = true;
                    break;
                }
            }
            if (returns_to_branch) {
                auto branch_labels = labels;
                bool ok = true;
                for (std::uint8_t i = 0; i < motif->len; ++i) {
                    if (!mark_label_in_context(branch_labels, motif->edge[i], A_LABEL)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    labels.swap(branch_labels);
                    closure_families |= family_bit(motif->family);
                    active.erase(current);
                    return std::popcount(closure_families) >= 2;
                }
            }
        }

        for (std::uint8_t i = 0; i < motif->len; ++i) {
            const auto& next = motif->edge[i];
            if (next == current) continue;
            if (active.find(next) != active.end()) continue;
            int next_radius = lattice_radius_from(root, next);
            if (now_reached && next_radius > current_radius) continue;
            candidates.push_back(CycleCandidate{motif, next, next_radius});
        }
    }

    std::sort(candidates.begin(), candidates.end(), [&](const CycleCandidate& lhs, const CycleCandidate& rhs) {
        if (now_reached) {
            if (lhs.radius != rhs.radius) return lhs.radius < rhs.radius;
        } else {
            if (lhs.radius != rhs.radius) return lhs.radius > rhs.radius;
        }
        if (lhs.motif->len != rhs.motif->len) return lhs.motif->len < rhs.motif->len;
        if (lhs.motif->family != rhs.motif->family) {
            return static_cast<int>(lhs.motif->family) < static_cast<int>(rhs.motif->family);
        }
        if (lhs.next.d != rhs.next.d) return lhs.next.d < rhs.next.d;
        return lhs.next.s < rhs.next.s;
    });
    if (static_cast<int>(candidates.size()) > limits.max_candidates_per_node) {
        ++stats.cutoffs;
        candidates.resize(static_cast<std::size_t>(limits.max_candidates_per_node));
    }

    for (const auto& candidate : candidates) {
        auto branch_labels = labels;
        bool ok = true;
        for (std::uint8_t i = 0; i < candidate.motif->len; ++i) {
            if (!mark_label_in_context(branch_labels, candidate.motif->edge[i], A_LABEL)) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;

        auto branch_active = active;
        std::uint32_t branch_families = closure_families;
        if (field_cycle_dfs(
                root,
                candidate.next,
                index,
                branch_labels,
                branch_active,
                candidate.motif,
                candidate.motif->family,
                candidate.motif->len,
                min_radius,
                now_reached,
                branch_families,
                limits,
                stats,
                depth + 1
            )) {
            labels.swap(branch_labels);
            closure_families = branch_families;
            active.erase(current);
            return true;
        }
        if (std::popcount(branch_families) > std::popcount(closure_families)) {
            closure_families = branch_families;
        }
    }

    active.erase(current);
    return std::popcount(closure_families) >= 2;
}

AssumptionProbe probe_target_assumption(
    std::uint64_t target,
    const ClassifyResult& result,
    char assumption
) {
    AssumptionProbe probe;
    probe.assumption = assumption;
    auto labels = result.labels;
    auto index = build_support_index(result);

    std::unordered_set<Coord, CoordHash> baseline_unsupported_defects;
    for (const auto& [coord, label] : labels) {
        if (label != D_LABEL) continue;
        auto supports = support_motifs_under(index, coord, labels);
        if (supports.empty()) baseline_unsupported_defects.insert(coord);
    }

    auto mark = [&](const Coord& coord, char label) -> bool {
        char old = label_from_map(labels, coord);
        if (old == label) return false;
        if (old != U_LABEL && old != label) {
            ++probe.conflicts;
            return false;
        }
        labels[coord] = label;
        return true;
    };

    for (const auto& [coord, node] : result.patch) {
        if (node.n != target) continue;
        ++probe.assumed;
        mark(coord, assumption);
    }

    std::unordered_map<std::uint64_t, std::vector<Coord>> by_norm;
    for (const auto& [coord, node] : result.patch) by_norm[node.n].push_back(coord);

    if (assumption == A_LABEL && probe.conflicts == 0) {
        SupportTreeLimits limits;
        SupportTreeStats stats;
        int failed_before_cutoff = 0;
        for (const auto& [coord, node] : result.core) {
            if (node.n != target) continue;
            ++probe.support_tree_checked;
            std::unordered_set<Coord, CoordHash> active;
            std::uint32_t closure_families = 0;
            bool structural_branch = field_cycle_dfs(
                    coord,
                    coord,
                    index,
                    labels,
                    active,
                    nullptr,
                    Family::CELL,
                    0,
                    COMPACT_CELL_RADIUS,
                    false,
                    closure_families,
                    limits,
                    stats,
                    0
                );
            if (structural_branch && std::popcount(closure_families) >= 2) {
                ++probe.support_tree_success;
            } else if (structural_branch && std::popcount(closure_families) < 2) {
                ++probe.support_tree_failure;
                ++probe.unsupported_atoms;
                ++stats.cutoffs;
            } else {
                ++probe.support_tree_failure;
                ++probe.unsupported_atoms;
                if (stats.cutoffs == 0) ++failed_before_cutoff;
            }
        }
        if (failed_before_cutoff != 0 && stats.cutoffs == 0) {
            ++probe.conflicts;
        }
        probe.support_tree_calls += stats.calls;
        probe.support_tree_cutoffs += stats.cutoffs;
    }

    if (assumption == D_LABEL && probe.conflicts == 0) {
        SupportTreeLimits limits;
        SupportTreeStats stats;
        int failed_before_cutoff = 0;
        for (const auto& [coord, node] : result.core) {
            if (node.n != target) continue;
            ++probe.support_tree_checked;
            if (prove_defect_support_tree(coord, index, labels, limits, stats, 0)) {
                ++probe.support_tree_success;
            } else {
                ++probe.support_tree_failure;
                ++probe.unsupported_defects;
                if (stats.cutoffs == 0) ++failed_before_cutoff;
            }
        }
        if (failed_before_cutoff != 0 && stats.cutoffs == 0) {
            ++probe.conflicts;
        }
        probe.support_tree_calls += stats.calls;
        probe.support_tree_cutoffs += stats.cutoffs;
    }

    while (probe.rounds < 64 && probe.conflicts == 0) {
        bool changed = false;

        std::unordered_set<std::uint64_t> defect_norms;
        for (const auto& [coord, label] : labels) {
            if (label == D_LABEL) {
                auto it = result.patch.find(coord);
                if (it != result.patch.end()) defect_norms.insert(it->second.n);
            }
        }
        for (auto n : defect_norms) {
            auto it = by_norm.find(n);
            if (it == by_norm.end()) continue;
            for (const auto& coord : it->second) {
                if (mark(coord, D_LABEL)) changed = true;
            }
        }

        for (const auto& [coord, label] : labels) {
            if (label != D_LABEL) continue;
            auto supports = support_motifs_under(index, coord, labels);
            if (supports.empty()) {
                if (baseline_unsupported_defects.find(coord) == baseline_unsupported_defects.end()) {
                    ++probe.unsupported_defects;
                    ++probe.conflicts;
                    break;
                }
            }
            if (supports.size() == 1) {
                const auto& motif = *supports.front();
                for (std::uint8_t i = 0; i < motif.len; ++i) {
                    const auto& other = motif.edge[i];
                    if (other == coord) continue;
                    if (mark(other, A_LABEL)) {
                        changed = true;
                        ++probe.forced_atoms;
                    }
                }
            }
        }
        if (probe.conflicts != 0) break;

        for (const auto& [coord, label] : labels) {
            if (label != A_LABEL) continue;
            auto supports = atom_support_motifs_under(index, coord, labels);
            if (supports.empty()) {
                ++probe.unsupported_atoms;
                ++probe.conflicts;
                break;
            }
        }
        if (probe.conflicts != 0) break;

        for (const auto& [coord, node] : result.core) {
            if (label_from_map(labels, coord) != U_LABEL) continue;
            auto defect_supports = support_motifs_under(index, coord, labels);
            auto atom_supports = atom_support_motifs_under(index, coord, labels);
            if (atom_supports.empty()) {
                if (mark(coord, D_LABEL)) changed = true;
            } else if (defect_supports.empty()) {
                if (mark(coord, A_LABEL)) {
                    changed = true;
                    ++probe.forced_atoms;
                }
            }
        }

        ++probe.rounds;
        if (!changed) break;
    }

    for (const auto& [coord, node] : result.core) {
        char label = label_from_map(labels, coord);
        if (label == A_LABEL) ++probe.final_atoms;
        else if (label == D_LABEL) ++probe.final_defects;
        else ++probe.final_unresolved;
    }
    return probe;
}

void print_assumption_probe(std::uint64_t target, const ClassifyResult& result) {
    for (char assumption : {A_LABEL, D_LABEL}) {
        auto probe = probe_target_assumption(target, result, assumption);
        std::cout << "assumption_probe"
                  << " target=" << target
                  << " assume=" << assumption
                  << " assumed_reps=" << probe.assumed
                  << " rounds=" << probe.rounds
                  << " conflicts=" << probe.conflicts
                  << " unsupported_defects=" << probe.unsupported_defects
                  << " unsupported_atoms=" << probe.unsupported_atoms
                  << " forced_atoms=" << probe.forced_atoms
                  << " support_checked=" << probe.support_tree_checked
                  << " support_success=" << probe.support_tree_success
                  << " support_failure=" << probe.support_tree_failure
                  << " support_calls=" << probe.support_tree_calls
                  << " support_cutoffs=" << probe.support_tree_cutoffs
                  << " final_A=" << probe.final_atoms
                  << " final_D=" << probe.final_defects
                  << " final_U=" << probe.final_unresolved
                  << "\n";
    }
}

std::unordered_map<Coord, LedgerState, CoordHash> compute_motif_ledger(
    const ClassifyResult& result
) {
    std::unordered_map<Coord, LedgerState, CoordHash> ledger;
    for (const auto& motif : result.motifs) {
        int defect_count = 0;
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            if (label_at(result, motif.edge[i]) == D_LABEL) ++defect_count;
        }
        int defect_capacity = static_cast<int>(motif.len) - 1;
        auto bit = family_bit(motif.family);
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            const auto& candidate = motif.edge[i];
            auto& state = ledger[candidate];
            state.touched |= bit;
            ++state.motifs;
            int other_defects = defect_count - (label_at(result, candidate) == D_LABEL ? 1 : 0);
            if (other_defects + 1 > defect_capacity) {
                state.excluded |= bit;
                ++state.excluded_motifs;
            }
        }
    }
    return ledger;
}

void print_target_ledger(std::uint64_t target, const ClassifyResult& result) {
    auto ledger = compute_motif_ledger(result);
    std::vector<std::pair<Coord, Node>> rows;
    for (const auto& [coord, node] : result.core) {
        if (node.n == target) rows.push_back({coord, node});
    }
    std::sort(rows.begin(), rows.end(), [](const auto& lhs, const auto& rhs) {
        if (lhs.first.d != rhs.first.d) return lhs.first.d < rhs.first.d;
        return lhs.first.s < rhs.first.s;
    });

    std::cout << "ledger target " << target
              << " reps " << rows.size()
              << " rounds " << result.rounds
              << " patch_nodes " << result.patch.size()
              << " motifs " << result.motifs.size()
              << "\n";
    if (rows.empty()) {
        std::cout << "ledger_note target_not_visible_in_core\n";
        return;
    }

    for (const auto& [coord, node] : rows) {
        LedgerState state;
        auto it = ledger.find(coord);
        if (it != ledger.end()) state = it->second;
        auto open = state.touched & ~state.excluded;
        char label = label_at(result, coord);
        auto seed_reason = initial_defect_reason(node);
        std::cout << "ledger_row"
                  << " coord=(" << coord.d << "," << coord.s << ")"
                  << " node=(" << node.a << "," << node.b << ")"
                  << " norm=" << node.n
                  << " label=" << label
                  << " motifs=" << state.motifs
                  << " excluded_motifs=" << state.excluded_motifs
                  << " touched=" << family_mask_string(state.touched)
                  << " excluded=" << family_mask_string(state.excluded)
                  << " open=" << family_mask_string(open);
        if (seed_reason) std::cout << " seed=\"" << *seed_reason << "\"";
        std::cout << "\n";
    }
}

void print_range_ledger(std::uint64_t target, const ClassifyResult& result, int limit) {
    auto ledger = compute_motif_ledger(result);
    auto domains = compute_combo_domains(result);
    std::vector<std::pair<Coord, Node>> rows(result.core.begin(), result.core.end());
    std::sort(rows.begin(), rows.end(), [](const auto& lhs, const auto& rhs) {
        if (lhs.second.n != rhs.second.n) return lhs.second.n < rhs.second.n;
        if (lhs.first.d != rhs.first.d) return lhs.first.d < rhs.first.d;
        return lhs.first.s < rhs.first.s;
    });

    int atoms = 0;
    int defects = 0;
    int unresolved = 0;
    int open_rows = 0;
    std::map<std::string, int> open_family_counts;
    for (const auto& [coord, node] : rows) {
        char label = label_at(result, coord);
        if (label == A_LABEL) ++atoms;
        else if (label == D_LABEL) ++defects;
        else ++unresolved;
        LedgerState state;
        auto it = ledger.find(coord);
        if (it != ledger.end()) state = it->second;
        auto open = state.touched & ~state.excluded;
        if (open != 0) {
            ++open_rows;
            open_family_counts[family_mask_string(open)] += 1;
        }
    }

    std::cout << "range_ledger"
              << " start=" << result.start
              << " end=" << result.end
              << " target=" << target
              << " core_nodes=" << rows.size()
              << " patch_nodes=" << result.patch.size()
              << " motifs=" << result.motifs.size()
              << " rounds=" << result.rounds
              << " A=" << atoms
              << " D=" << defects
              << " U=" << unresolved
              << " open_rows=" << open_rows
              << "\n";
    std::cout << "range_open_families";
    if (open_family_counts.empty()) {
        std::cout << " -";
    } else {
        for (const auto& [families, count] : open_family_counts) {
            std::cout << " " << families << ":" << count;
        }
    }
    std::cout << "\n";

    int emitted = 0;
    for (const auto& [coord, node] : rows) {
        if (limit >= 0 && emitted >= limit) break;
        LedgerState state;
        auto it = ledger.find(coord);
        if (it != ledger.end()) state = it->second;
        auto open = state.touched & ~state.excluded;
        char label = label_at(result, coord);
        auto seed_reason = initial_defect_reason(node);
        ComboDomain domain;
        auto domain_it = domains.find(coord);
        if (domain_it != domains.end()) domain = domain_it->second;
        std::cout << "range_row"
                  << " focus=" << (node.n == target ? "target" : "-")
                  << " norm=" << node.n
                  << " coord=(" << coord.d << "," << coord.s << ")"
                  << " node=(" << node.a << "," << node.b << ")"
                  << " label=" << label
                  << " domain=" << combo_domain_string(domain, label)
                  << " domain_motifs=" << domain.motif_count
                  << " domain_combos=" << domain.combo_count
                  << " impossible_motifs=" << domain.impossible_count
                  << " motifs=" << state.motifs
                  << " excluded_motifs=" << state.excluded_motifs
                  << " touched=" << family_mask_string(state.touched)
                  << " excluded=" << family_mask_string(state.excluded)
                  << " open=" << family_mask_string(open);
        if (seed_reason) std::cout << " seed=\"" << *seed_reason << "\"";
        std::cout << "\n";
        ++emitted;
    }
    if (limit >= 0 && static_cast<int>(rows.size()) > limit) {
        std::cout << "range_ledger_truncated emitted=" << limit
                  << " total=" << rows.size()
                  << "\n";
    }
}

void print_combo_ledger(std::uint64_t target, const ClassifyResult& result, int limit) {
    struct MotifRow {
        bool touches_target = false;
        const Motif* motif = nullptr;
    };
    std::vector<MotifRow> rows;
    rows.reserve(result.motifs.size());
    for (const auto& motif : result.motifs) {
        bool touches_target = false;
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            auto it = result.patch.find(motif.edge[i]);
            if (it != result.patch.end() && it->second.n == target) touches_target = true;
        }
        rows.push_back(MotifRow{touches_target, &motif});
    }
    std::sort(rows.begin(), rows.end(), [](const MotifRow& lhs, const MotifRow& rhs) {
        if (lhs.touches_target != rhs.touches_target) return lhs.touches_target > rhs.touches_target;
        if (lhs.motif->family != rhs.motif->family) {
            return static_cast<int>(lhs.motif->family) < static_cast<int>(rhs.motif->family);
        }
        if (lhs.motif->edge[0].d != rhs.motif->edge[0].d) return lhs.motif->edge[0].d < rhs.motif->edge[0].d;
        return lhs.motif->edge[0].s < rhs.motif->edge[0].s;
    });

    std::cout << "combo_ledger target " << target
              << " motifs " << rows.size()
              << " limit " << limit
              << "\n";
    int emitted = 0;
    for (const auto& row : rows) {
        if (limit >= 0 && emitted >= limit) break;
        const auto& motif = *row.motif;
        auto allowed = allowed_defect_masks(motif, result);
        std::cout << "combo_row"
                  << " focus=" << (row.touches_target ? "target" : "-")
                  << " family=" << family_name(motif.family)
                  << " len=" << static_cast<int>(motif.len)
                  << " allowed=" << allowed.size()
                  << " edge=";
        for (std::uint8_t i = 0; i < motif.len; ++i) {
            const auto& coord = motif.edge[i];
            auto it = result.patch.find(coord);
            if (i != 0) std::cout << "|";
            if (it == result.patch.end()) {
                std::cout << static_cast<int>(i) << ":missing@(" << coord.d << "," << coord.s << ")";
            } else {
                std::cout << static_cast<int>(i) << ":"
                          << it->second.n
                          << "@(" << coord.d << "," << coord.s << ")"
                          << ":" << label_at(result, coord);
            }
        }
        std::cout << " combos=";
        if (allowed.empty()) {
            std::cout << "IMPOSSIBLE";
        } else {
            int combo_emit = 0;
            for (auto mask : allowed) {
                if (combo_emit != 0) std::cout << ",";
                if (combo_emit >= 12) {
                    std::cout << "...";
                    break;
                }
                std::cout << assignment_string(mask, motif.len);
                ++combo_emit;
            }
        }
        std::cout << "\n";
        ++emitted;
    }
    if (limit >= 0 && static_cast<int>(rows.size()) > limit) {
        std::cout << "combo_ledger_truncated emitted=" << limit
                  << " total=" << rows.size()
                  << "\n";
    }
}

void print_rectangle_cycles(std::uint64_t target, const ClassifyResult& result, int sample) {
    if (sample <= 0) return;
    for (const auto& [coord, node] : result.core) {
        if (node.n != target) continue;
        auto probe = rectangle_cycle_probe(coord, result, 0);
        std::cout << "rectangle_fiber"
                  << " coord=(" << coord.d << "," << coord.s << ")"
                  << " node=(" << node.a << "," << node.b << "," << node.n << ")"
                  << " label=" << label_at(result, coord)
                  << " count=" << probe.count
                  << " area=" << probe.area
                  << " max_area=" << probe.max_area
                  << " families=" << family_mask_string(probe.family_mask)
                  << "\n";
        int emitted = 0;
        for (const auto& cycle : probe.cycles) {
            if (emitted++ >= sample) break;
            std::cout << " rectangle"
                      << " area=" << cycle.area
                      << " vectors=(" << cycle.vectors[0] << "," << cycle.vectors[1] << ")"
                      << " corners=";
            for (const auto& corner : cycle.corners) {
                std::cout << "(" << corner.d << "," << corner.s << ")";
            }
            std::cout << " norms=";
            for (auto norm : cycle.norms) std::cout << norm << ",";
            std::cout << "\n";
        }
    }
}

TargetResult classify_target(
    std::uint64_t target,
    int start_radius,
    int max_radius,
    int patch_depth,
    bool optimized = true,
    bool use_gcd_walls = false,
    int motif_workers = 1,
    bool use_core_enumeration = true,
    bool use_fiber_defect_closure = false,
    bool use_primitive_split_closure = false,
    bool use_conjunction_search = false,
    double cycle_area_threshold = 4.0,
    bool truth_audit = false,
    Profile* profile = nullptr,
    ClassifyResult* final_classification = nullptr
) {
    TargetResult last;
    last.target = target;
    last.missing = true;
    std::vector<int> offsets = {1, -1, 0};
    for (int radius = start_radius; radius <= max_radius; radius *= 2) {
        for (int offset : offsets) {
            auto center = static_cast<std::uint64_t>(static_cast<long long>(target) + offset);
            auto result = classify(
                center - radius,
                static_cast<std::uint64_t>(2 * radius + 1),
                patch_depth,
                optimized,
                use_gcd_walls,
                motif_workers,
                use_core_enumeration,
                use_fiber_defect_closure,
                use_primitive_split_closure,
                use_conjunction_search,
                profile
            );
            TargetResult current;
            current.target = target;
            current.radius = radius;
            current.offset = offset;
            current.missing = false;

            if (use_conjunction_search) {
                auto atom_probe = probe_target_assumption(target, result, A_LABEL);
                current.atom_branch_checked = atom_probe.support_tree_checked;
                current.atom_branch_success = atom_probe.support_tree_success;
                current.atom_branch_failure = atom_probe.support_tree_failure;
                current.atom_branch_conflicts = atom_probe.conflicts;
                current.atom_branch_cutoffs = atom_probe.support_tree_cutoffs;
                bool atom_possible =
                    atom_probe.conflicts == 0 &&
                    atom_probe.support_tree_cutoffs == 0 &&
                    atom_probe.support_tree_checked > 0 &&
                    atom_probe.support_tree_success == atom_probe.support_tree_checked;
                bool atom_impossible =
                    atom_probe.support_tree_cutoffs == 0 &&
                    atom_probe.support_tree_checked > 0 &&
                    (atom_probe.conflicts != 0 || atom_probe.support_tree_failure != 0);
                char target_label = U_LABEL;
                if (atom_possible) {
                    target_label = A_LABEL;
                } else if (atom_impossible) {
                    target_label = D_LABEL;
                }
                if (target_label != U_LABEL) {
                    for (const auto& [coord, node] : result.patch) {
                        if (node.n == target) result.labels[coord] = target_label;
                    }
                }
            }

            for (const auto& [coord, node] : result.core) {
                if (node.n != target) continue;
                auto probe = rectangle_cycle_probe(coord, result);
                current.rectangle_cycle_count += probe.count;
                current.rectangle_cycle_area += probe.area;
                current.rectangle_cycle_max_area = std::max(current.rectangle_cycle_max_area, probe.max_area);
                current.rectangle_cycle_families |= probe.family_mask;
                if (result.labels.at(coord) == U_LABEL && probe.area >= cycle_area_threshold) {
                    result.labels[coord] = A_LABEL;
                }
            }

            for (const auto& [coord, node] : result.core) {
                if (node.n != target) continue;
                ++current.reps;
                char label = result.labels.at(coord);
                if (label == A_LABEL) ++current.a_count;
                else if (label == D_LABEL) ++current.d_count;
                else ++current.u_count;
                if (truth_audit && label != U_LABEL && label != truth_label(node)) ++current.wrong;
            }
            if (current.reps == 0) continue;
            last = current;
            if (final_classification != nullptr) *final_classification = result;
            if (current.u_count == 0) return current;
        }
    }
    return last;
}

std::vector<std::uint64_t> sample_visible_norms(std::uint64_t start, std::uint64_t span, int count) {
    auto core = enumerate_core(start, start + span);
    std::set<std::uint64_t> unique_set;
    for (const auto& [coord, node] : core) unique_set.insert(node.n);
    std::vector<std::uint64_t> unique(unique_set.begin(), unique_set.end());
    if (unique.empty() || count <= 0) return {};
    if (static_cast<int>(unique.size()) <= count) return unique;
    std::vector<std::uint64_t> sample;
    sample.reserve(count);
    for (int i = 0; i < count; ++i) {
        std::size_t idx = static_cast<std::size_t>(
            std::llround(static_cast<long double>(i) * (unique.size() - 1) / (count - 1))
        );
        sample.push_back(unique[idx]);
    }
    return sample;
}

void print_profile(const Profile& p) {
    auto per_call = [&](double value) -> double {
        return p.classify_calls == 0 ? 0.0 : value / static_cast<double>(p.classify_calls);
    };
    std::cout << "profile_calls " << p.classify_calls << "\n";
    std::cout << "profile_fixed_rounds " << p.fixed_rounds << "\n";
    std::cout << "profile_motifs " << p.motifs << "\n";
    std::cout << "profile_wall_pairs " << p.wall_pairs << "\n";
    std::cout << "profile_motif_pair_checks " << p.motif_pair_checks << "\n";
    std::cout << "profile_wall_marks " << p.wall_marks << "\n";
    std::cout << "profile_motif_defect_marks " << p.motif_defect_marks << "\n";
    std::cout << "profile_rule_marks"
              << " seed=" << p.seed_marks
              << " same_norm=" << p.same_norm_marks
              << " fiber_defect=" << p.fiber_defect_marks
              << " primitive_atom=" << p.primitive_atom_marks
              << " witness_atom=" << p.witness_atom_marks
              << "\n";
    std::cout << "profile_ms"
              << " enumerate=" << p.enumerate_ms
              << " patch=" << p.patch_ms
              << " motifs=" << p.motif_ms
              << " seed=" << p.seed_ms
              << " static_wall=" << p.static_wall_ms
              << " fixed_loop=" << p.fixed_loop_ms
              << " same_norm=" << p.same_norm_ms
              << " motif_wall=" << p.motif_wall_ms
              << " atom_witness=" << p.atom_witness_ms
              << " primitive_split=" << p.primitive_split_ms
              << "\n";
    std::cout << "profile_per_call_ms"
              << " enumerate=" << per_call(p.enumerate_ms)
              << " patch=" << per_call(p.patch_ms)
              << " motifs=" << per_call(p.motif_ms)
              << " seed=" << per_call(p.seed_ms)
              << " static_wall=" << per_call(p.static_wall_ms)
              << " fixed_loop=" << per_call(p.fixed_loop_ms)
              << " same_norm=" << per_call(p.same_norm_ms)
              << " motif_wall=" << per_call(p.motif_wall_ms)
              << " atom_witness=" << per_call(p.atom_witness_ms)
              << " primitive_split=" << per_call(p.primitive_split_ms)
              << "\n";
}

std::uint64_t parse_u64(const std::string& s) {
    return static_cast<std::uint64_t>(std::stoull(s));
}

void bench_singles(int argc, char** argv) {
    std::uint64_t start = 1000050000037ULL;
    std::uint64_t span = 20000;
    int count = 100;
    int radius = 20;
    int max_radius = 160;
    int patch_depth = 1;
    int mr_repeat = 0;
    int motif_workers = 1;
    int target_workers = static_cast<int>(std::max(1u, std::thread::hardware_concurrency()));
    double cycle_area_threshold = 4.0;
    bool optimized = true;
    bool profile = false;
    bool use_gcd_walls = false;
    bool use_core_enumeration = true;
    bool use_fiber_defect_closure = false;
    bool use_primitive_split_closure = false;
    bool use_conjunction_search = false;
    bool truth_audit = false;
    bool gaussian_coordinates = true;
    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        auto next = [&]() -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "missing value for " << arg << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (arg == "--start") start = parse_u64(next());
        else if (arg == "--span") span = parse_u64(next());
        else if (arg == "--count") count = std::stoi(next());
        else if (arg == "--context-radius") radius = std::stoi(next());
        else if (arg == "--max-radius") max_radius = std::stoi(next());
        else if (arg == "--patch-depth") patch_depth = std::stoi(next());
        else if (arg == "--motif-workers") motif_workers = std::stoi(next());
        else if (arg == "--target-workers") target_workers = std::stoi(next());
        else if (arg == "--cycle-area-threshold") cycle_area_threshold = std::stod(next());
        else if (arg == "--mr-repeat") mr_repeat = std::stoi(next());
        else if (arg == "--baseline") optimized = false;
        else if (arg == "--profile") profile = true;
        else if (arg == "--gcd-walls") use_gcd_walls = true;
        else if (arg == "--no-gcd-walls") use_gcd_walls = false;
        else if (arg == "--enumerate-core") use_core_enumeration = true;
        else if (arg == "--no-enumerate-core") use_core_enumeration = false;
        else if (arg == "--motif-only") {
            use_fiber_defect_closure = false;
            use_primitive_split_closure = false;
        }
        else if (arg == "--conjunction-search") use_conjunction_search = true;
        else if (arg == "--no-conjunction-search") use_conjunction_search = false;
        else if (arg == "--truth-audit") truth_audit = true;
        else if (arg == "--no-truth-audit") truth_audit = false;
        else if (arg == "--gaussian-coordinates") gaussian_coordinates = true;
        else if (arg == "--no-gaussian-coordinates") gaussian_coordinates = true;
        else if (arg == "--no-fiber-defect") use_fiber_defect_closure = false;
        else if (arg == "--no-primitive-split") use_primitive_split_closure = false;
        else if (arg == "--fiber-defect") use_fiber_defect_closure = true;
        else if (arg == "--primitive-split") use_primitive_split_closure = true;
    }

    auto targets = sample_visible_norms(start, span, count);
    Profile aggregate_profile;
    auto t0 = std::chrono::steady_clock::now();
    std::vector<TargetResult> results(targets.size());
    int workers = std::max(1, target_workers);
    workers = std::min<int>(workers, static_cast<int>(std::max<std::size_t>(1, targets.size())));
    std::vector<Profile> profile_partials(workers);
    if (workers == 1) {
        for (std::size_t i = 0; i < targets.size(); ++i) {
            results[i] = classify_target(
                targets[i],
                radius,
                max_radius,
                patch_depth,
                optimized,
                use_gcd_walls,
                motif_workers,
                use_core_enumeration,
                use_fiber_defect_closure,
                use_primitive_split_closure,
                use_conjunction_search,
                cycle_area_threshold,
                truth_audit,
                &profile_partials[0]
            );
        }
    } else {
        std::atomic<std::size_t> next_index{0};
        std::vector<std::thread> threads;
        threads.reserve(workers);
        for (int worker = 0; worker < workers; ++worker) {
            threads.emplace_back([&, worker] {
                while (true) {
                    std::size_t i = next_index.fetch_add(1, std::memory_order_relaxed);
                    if (i >= targets.size()) break;
                    results[i] = classify_target(
                        targets[i],
                        radius,
                        max_radius,
                        patch_depth,
                        optimized,
                        use_gcd_walls,
                        motif_workers,
                        use_core_enumeration,
                        use_fiber_defect_closure,
                        use_primitive_split_closure,
                        use_conjunction_search,
                        cycle_area_threshold,
                        truth_audit,
                        &profile_partials[worker]
                    );
                }
            });
        }
        for (auto& thread : threads) thread.join();
    }
    for (const auto& partial : profile_partials) {
        aggregate_profile.add(partial);
    }
    auto t1 = std::chrono::steady_clock::now();

    int reps = 0, atoms = 0, defects = 0, unresolved = 0, wrong = 0, missing = 0;
    std::map<int, int> radius_counts;
    for (const auto& r : results) {
        if (r.missing) {
            ++missing;
            continue;
        }
        reps += r.reps;
        atoms += r.a_count;
        defects += r.d_count;
        unresolved += r.u_count;
        wrong += r.wrong;
        radius_counts[r.radius] += 1;
    }
    auto classifier_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    std::uint64_t mr_atoms = 0;
    auto mr0 = std::chrono::steady_clock::now();
    for (int r = 0; r < mr_repeat; ++r) {
        for (auto n : targets) {
            if (is_probable_prime(n)) ++mr_atoms;
        }
    }
    auto mr1 = std::chrono::steady_clock::now();
    auto mr_ms = std::chrono::duration<double, std::milli>(mr1 - mr0).count();

    std::cout << "selection_range " << start << " " << (start + span) << "\n";
    std::cout << "selected " << targets.size() << "\n";
    if (!targets.empty()) {
        std::cout << "sample_first";
        for (std::size_t i = 0; i < std::min<std::size_t>(10, targets.size()); ++i) std::cout << " " << targets[i];
        std::cout << "\n";
        std::cout << "sample_last";
        for (std::size_t i = targets.size() > 10 ? targets.size() - 10 : 0; i < targets.size(); ++i) std::cout << " " << targets[i];
        std::cout << "\n";
    }
    std::cout << "classifier_ms " << classifier_ms << "\n";
    std::cout << "classifier_per_target_ms " << (targets.empty() ? 0 : classifier_ms / targets.size()) << "\n";
    std::cout << "classifier_path " << (optimized ? "optimized" : "baseline") << "\n";
    std::cout << "gcd_walls " << (use_gcd_walls ? "on" : "off") << "\n";
    std::cout << "core_enumeration " << (use_core_enumeration ? "on" : "off") << "\n";
    std::cout << "field_coordinates compact-dual-D/S\n";
    std::cout << "fiber_defect_closure " << (use_fiber_defect_closure ? "on" : "off") << "\n";
    std::cout << "primitive_split_closure " << (use_primitive_split_closure ? "on" : "off") << "\n";
    std::cout << "conjunction_search " << (use_conjunction_search ? "on" : "off") << "\n";
    std::cout << "truth_audit " << (truth_audit ? "on" : "off") << "\n";
    std::cout << "cycle_area_threshold " << cycle_area_threshold << "\n";
    std::cout << "motif_workers " << motif_workers << "\n";
    std::cout << "target_workers " << workers << "\n";
    std::cout << "summary targets=" << results.size() << " reps=" << reps << " A=" << atoms
              << " D=" << defects << " U=" << unresolved << " wrong=" << wrong
              << " missing=" << missing << "\n";
    std::cout << "radius_counts";
    for (const auto& [r, c] : radius_counts) std::cout << " " << r << ":" << c;
    std::cout << "\n";
    std::cout << "mr_repeat " << mr_repeat << "\n";
    std::cout << "mr_tests " << (targets.size() * static_cast<std::size_t>(mr_repeat)) << "\n";
    std::cout << "mr_ms " << mr_ms << "\n";
    std::cout << "mr_per_test_ms " << (targets.empty() || mr_repeat == 0 ? 0 : mr_ms / (targets.size() * static_cast<std::size_t>(mr_repeat))) << "\n";
    std::cout << "mr_atoms_counter " << mr_atoms << "\n";
    if (profile) print_profile(aggregate_profile);
}

void classify_one(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "usage: " << argv[0] << " --target N [--context-radius 20] [--max-radius 160]\n";
        std::exit(2);
    }
    std::uint64_t target = 0;
    int radius = 20;
    int max_radius = 160;
    int patch_depth = 1;
    int motif_workers = 1;
    double cycle_area_threshold = 4.0;
    bool optimized = true;
    bool profile = false;
    bool use_gcd_walls = false;
    bool use_core_enumeration = true;
    bool use_fiber_defect_closure = false;
    bool use_primitive_split_closure = false;
    bool use_conjunction_search = false;
    bool truth_audit = false;
    bool gaussian_coordinates = true;
    bool ledger = false;
    bool assumption_probe = false;
    int ledger_limit = 160;
    int cycle_sample = 0;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto next = [&]() -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "missing value for " << arg << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (arg == "--target") target = parse_u64(next());
        else if (arg == "--context-radius") radius = std::stoi(next());
        else if (arg == "--max-radius") max_radius = std::stoi(next());
        else if (arg == "--patch-depth") patch_depth = std::stoi(next());
        else if (arg == "--motif-workers") motif_workers = std::stoi(next());
        else if (arg == "--cycle-area-threshold") cycle_area_threshold = std::stod(next());
        else if (arg == "--baseline") optimized = false;
        else if (arg == "--profile") profile = true;
        else if (arg == "--ledger") ledger = true;
        else if (arg == "--assumption-probe") assumption_probe = true;
        else if (arg == "--ledger-limit") ledger_limit = std::stoi(next());
        else if (arg == "--cycle-sample") cycle_sample = std::stoi(next());
        else if (arg == "--gcd-walls") use_gcd_walls = true;
        else if (arg == "--no-gcd-walls") use_gcd_walls = false;
        else if (arg == "--enumerate-core") use_core_enumeration = true;
        else if (arg == "--no-enumerate-core") use_core_enumeration = false;
        else if (arg == "--motif-only") {
            use_fiber_defect_closure = false;
            use_primitive_split_closure = false;
        }
        else if (arg == "--conjunction-search") use_conjunction_search = true;
        else if (arg == "--no-conjunction-search") use_conjunction_search = false;
        else if (arg == "--truth-audit") truth_audit = true;
        else if (arg == "--no-truth-audit") truth_audit = false;
        else if (arg == "--gaussian-coordinates") gaussian_coordinates = true;
        else if (arg == "--no-gaussian-coordinates") gaussian_coordinates = true;
        else if (arg == "--no-fiber-defect") use_fiber_defect_closure = false;
        else if (arg == "--no-primitive-split") use_primitive_split_closure = false;
        else if (arg == "--fiber-defect") use_fiber_defect_closure = true;
        else if (arg == "--primitive-split") use_primitive_split_closure = true;
    }
    Profile aggregate_profile;
    ClassifyResult final_classification;
    auto result = classify_target(
        target,
        radius,
        max_radius,
        patch_depth,
        optimized,
        use_gcd_walls,
        motif_workers,
        use_core_enumeration,
        use_fiber_defect_closure,
        use_primitive_split_closure,
        use_conjunction_search,
        cycle_area_threshold,
        truth_audit,
        &aggregate_profile,
        &final_classification
    );
    if (result.missing) {
        std::cout << "target " << target << " missing\n";
        if (profile) print_profile(aggregate_profile);
        return;
    }
    std::cout << "target " << target << " radius " << result.radius << " offset " << result.offset
              << " reps " << result.reps << " A " << result.a_count << " D " << result.d_count
              << " U " << result.u_count << " wrong " << result.wrong
              << " atom_branch " << result.atom_branch_success << "/" << result.atom_branch_checked
              << " atom_fail " << result.atom_branch_failure
              << " atom_conflicts " << result.atom_branch_conflicts
              << " atom_cutoffs " << result.atom_branch_cutoffs
              << " rectangle_cycles " << result.rectangle_cycle_count
              << " rectangle_area " << result.rectangle_cycle_area
              << " rectangle_max_area " << result.rectangle_cycle_max_area
              << " rectangle_families " << family_mask_string(result.rectangle_cycle_families)
              << " cycle_area_threshold " << cycle_area_threshold
              << " path " << (optimized ? "optimized" : "baseline")
              << " gcd_walls " << (use_gcd_walls ? "on" : "off")
              << " core_enumeration " << (use_core_enumeration ? "on" : "off")
              << " field_coordinates compact-dual-D/S"
              << " fiber_defect_closure " << (use_fiber_defect_closure ? "on" : "off")
              << " primitive_split_closure " << (use_primitive_split_closure ? "on" : "off")
              << " conjunction_search " << (use_conjunction_search ? "on" : "off")
              << " truth_audit " << (truth_audit ? "on" : "off")
              << " motif_workers " << motif_workers << "\n";
    if (ledger) {
        print_range_ledger(target, final_classification, ledger_limit);
        print_combo_ledger(target, final_classification, ledger_limit);
        print_target_ledger(target, final_classification);
    }
    print_rectangle_cycles(target, final_classification, cycle_sample);
    if (assumption_probe) print_assumption_probe(target, final_classification);
    if (profile) print_profile(aggregate_profile);
}

} // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "--bench-singles") {
        bench_singles(argc, argv);
        return 0;
    }
    if (argc >= 2 && std::string(argv[1]) == "--target") {
        classify_one(argc, argv);
        return 0;
    }
    std::cerr << "usage:\n"
              << "  " << argv[0] << " --bench-singles [--start N] [--span N] [--count N] [--profile] [--baseline] [--gcd-walls] [--fiber-defect] [--primitive-split] [--no-enumerate-core] [--motif-only] [--motif-workers N] [--target-workers N] [--cycle-area-threshold X]\n"
              << "  " << argv[0] << " --target N [--context-radius 20] [--max-radius 160] [--profile] [--ledger] [--assumption-probe] [--ledger-limit N] [--baseline] [--gcd-walls] [--fiber-defect] [--primitive-split] [--no-enumerate-core] [--motif-only] [--conjunction-search] [--motif-workers N] [--cycle-area-threshold X] [--cycle-sample N]\n";
    return 2;
}
