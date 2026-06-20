#include <algorithm>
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
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Compiled compact-dual defect sweep.
//
// This is a C++ translation of local_compact_dual_defect_sweep.py for speed
// tests.  It intentionally keeps the same local motif classifier:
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

struct Motif {
    std::string kind;
    std::vector<Coord> edge;
};

struct ClassifyResult {
    std::unordered_map<Coord, Node, CoordHash> core;
    std::unordered_map<Coord, char, CoordHash> labels;
    int rounds = 0;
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
};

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
    bool ramified_two = (d0 == 0 && s0 == 2);
    if (!odd_pair && !ramified_two) return std::nullopt;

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
    std::uint64_t max_a = isqrt_u64(end);
    nodes.reserve(1024);
    for (std::uint64_t a = 1; a <= max_a; ++a) {
        __uint128_t aa128 = (__uint128_t)a * a;
        if (aa128 > end) break;
        std::uint64_t aa = static_cast<std::uint64_t>(aa128);
        std::uint64_t lo2 = aa < start ? start - aa : 0;
        std::uint64_t hi2 = end - aa;
        std::uint64_t lo = isqrt_u64(lo2);
        if ((__uint128_t)lo * lo < lo2) ++lo;
        std::uint64_t hi = isqrt_u64(hi2);
        for (std::uint64_t b = lo; b <= hi; ++b) {
            __uint128_t n128 = (__uint128_t)a * a + (__uint128_t)b * b;
            std::uint64_t n = static_cast<std::uint64_t>(n128);
            if (start <= n && n <= end) {
                Coord coord = node_to_coord(a, b);
                if (coord_to_node(coord).has_value()) nodes[coord] = Node{a, b, n};
            }
            if (b == std::numeric_limits<std::uint64_t>::max()) break;
        }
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
            std::vector<Coord> offsets;
            offsets.reserve(1600);
            for (const auto& dir : DIRS) {
                for (int step = -8; step <= 8; ++step) {
                    offsets.push_back(Coord{coord.d + 2LL * step * dir.dx, coord.s + 2LL * step * dir.dy});
                }
                for (int rho : PAIR_RADII) {
                    offsets.push_back(Coord{coord.d + 2LL * rho * dir.dx, coord.s + 2LL * rho * dir.dy});
                    offsets.push_back(Coord{coord.d - 2LL * rho * dir.dx, coord.s - 2LL * rho * dir.dy});
                }
            }
            for (int u : {-2, 0, 2}) {
                for (int v : {-2, 0, 2}) offsets.push_back(Coord{coord.d + u, coord.s + v});
            }
            for (int radius = 1; radius <= COMPACT_CELL_RADIUS; ++radius) {
                for (int u = -radius; u <= radius; ++u) {
                    for (int v = -radius; v <= radius; ++v) {
                        if (u == 0 && v == 0) continue;
                        if (std::max(std::abs(u), std::abs(v)) != radius) continue;
                        offsets.push_back(Coord{coord.d + 2LL * u, coord.s + 2LL * v});
                    }
                }
            }
            for (const auto& next : offsets) {
                auto before = nodes.size();
                add_coord(next, nodes, bounds);
                if (nodes.size() != before) new_frontier.insert(next);
            }
        }
        frontier.swap(new_frontier);
    }
    return nodes;
}

std::string motif_family(const std::string& kind) {
    if (kind.rfind("d+", 0) == 0) return "d+";
    if (kind.rfind("d-", 0) == 0) return "d-";
    if (kind.rfind("h", 0) == 0) return "h";
    if (kind.rfind("v", 0) == 0) return "v";
    if (kind == "sq2" || kind == "square") return "square";
    return kind;
}

std::vector<Motif> motif_candidates(
    const std::unordered_map<Coord, Node, CoordHash>& nodes,
    const std::unordered_set<Coord, CoordHash>& anchors
) {
    std::unordered_set<Coord, CoordHash> coords;
    coords.reserve(nodes.size());
    for (const auto& [coord, node] : nodes) coords.insert(coord);

    std::vector<Motif> motifs;
    std::set<std::vector<Coord>> seen;

    auto add = [&](const std::string& kind, std::vector<Coord> edge) {
        for (const auto& c : edge) {
            if (coords.find(c) == coords.end()) return;
        }
        bool touches_anchor = false;
        for (const auto& c : edge) {
            if (anchors.find(c) != anchors.end()) {
                touches_anchor = true;
                break;
            }
        }
        if (!touches_anchor) return;
        auto key = edge;
        std::sort(key.begin(), key.end());
        if (seen.insert(key).second) motifs.push_back(Motif{kind, std::move(edge)});
    };

    for (const auto& origin : anchors) {
        long long d0 = origin.d;
        long long s0 = origin.s;

        for (long long u : {d0 - 1, d0 + 1}) {
            if (u % 10 != 0) continue;
            for (long long v : {s0 - 1, s0 + 1}) {
                if (v % 10 != 0) continue;
                add("square", {Coord{u - 1, v - 1}, Coord{u + 1, v - 1}, Coord{u + 1, v + 1}, Coord{u - 1, v + 1}});
            }
        }

        if (pos_mod(s0, 10) == 5) {
            for (long long c : {d0 - 3, d0 - 1, d0 + 1, d0 + 3}) {
                if (c % 10 == 0) add("h4", {Coord{c - 3, s0}, Coord{c - 1, s0}, Coord{c + 1, s0}, Coord{c + 3, s0}});
            }
        }
        if (pos_mod(d0, 10) == 5) {
            for (long long c : {s0 - 3, s0 - 1, s0 + 1, s0 + 3}) {
                if (c % 10 == 0) add("v4", {Coord{d0, c - 3}, Coord{d0, c - 1}, Coord{d0, c + 1}, Coord{d0, c + 3}});
            }
        }

        for (int ox : {0, -2}) {
            for (int oy : {0, -2}) {
                add("sq2", {Coord{d0 + ox, s0 + oy}, Coord{d0 + ox + 2, s0 + oy},
                            Coord{d0 + ox, s0 + oy + 2}, Coord{d0 + ox + 2, s0 + oy + 2}});
            }
        }

        for (const auto& dir : DIRS) {
            for (int length : RUN_LENGTHS) {
                for (int index = 0; index < length; ++index) {
                    Coord start{d0 - 2LL * index * dir.dx, s0 - 2LL * index * dir.dy};
                    std::vector<Coord> edge;
                    for (int i = 0; i < length; ++i) {
                        edge.push_back(Coord{start.d + 2LL * i * dir.dx, start.s + 2LL * i * dir.dy});
                    }
                    add(std::string(dir.name) + std::to_string(length), edge);
                }
            }
            for (int rho : PAIR_RADII) {
                add(std::string("rho") + std::to_string(rho) + ":" + dir.name,
                    {Coord{d0, s0}, Coord{d0 + 2LL * rho * dir.dx, s0 + 2LL * rho * dir.dy}});
                add(std::string("rho") + std::to_string(rho) + ":" + dir.name,
                    {Coord{d0 - 2LL * rho * dir.dx, s0 - 2LL * rho * dir.dy}, Coord{d0, s0}});
            }
        }

        for (int radius = 1; radius <= COMPACT_CELL_RADIUS; ++radius) {
            for (int u = -radius; u <= radius; ++u) {
                for (int v = -radius; v <= radius; ++v) {
                    if (u == 0 && v == 0) continue;
                    if (std::max(std::abs(u), std::abs(v)) != radius) continue;
                    add("cell", {Coord{d0, s0}, Coord{d0 + 2LL * u, s0 + 2LL * v}});
                }
            }
        }
    }
    return motifs;
}

std::optional<std::string> initial_defect_reason(const Node& node) {
    if (node.n % 5 == 0) return std::string("split-5 product");
    auto g = std::gcd(node.a, node.b);
    if (g > 1) return std::string("imprimitive Gaussian node");
    return std::nullopt;
}

bool primitive_node(const Coord& coord) {
    auto node = coord_to_node(coord);
    if (!node) return false;
    return std::gcd(node->a, node->b) == 1;
}

ClassifyResult classify(std::uint64_t start, std::uint64_t width, int patch_depth) {
    std::uint64_t end = start + width - 1;
    auto core = enumerate_core(start, end);
    auto patch = build_patch(core, patch_depth);
    std::unordered_set<Coord, CoordHash> anchors;
    anchors.reserve(core.size());
    for (const auto& [coord, node] : core) anchors.insert(coord);
    auto motifs = motif_candidates(patch, anchors);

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

    for (const auto& [coord, node] : patch) {
        if (initial_defect_reason(node)) mark_defect(coord);
    }

    int rounds = 0;
    while (true) {
        bool changed = false;
        for (const auto& [n, fiber] : core_by_norm) {
            bool has_defect = false;
            for (const auto& coord : fiber) {
                if (get_label(coord) == D_LABEL) {
                    has_defect = true;
                    break;
                }
            }
            if (has_defect) {
                for (const auto& coord : fiber) changed = mark_defect(coord) || changed;
            } else if (fiber.size() > 2) {
                for (const auto& coord : fiber) changed = mark_defect(coord) || changed;
            }
        }

        std::unordered_set<std::uint64_t> defect_norms;
        for (const auto& [coord, label] : labels) {
            if (label == D_LABEL) defect_norms.insert(patch[coord].n);
        }
        for (auto n : defect_norms) {
            auto it = by_norm.find(n);
            if (it == by_norm.end()) continue;
            for (const auto& coord : it->second) changed = mark_defect(coord) || changed;
        }

        for (const auto& motif : motifs) {
            for (std::size_t i = 0; i < motif.edge.size(); ++i) {
                for (std::size_t j = i + 1; j < motif.edge.size(); ++j) {
                    auto nx = patch[motif.edge[i]].n;
                    auto ny = patch[motif.edge[j]].n;
                    auto g = std::gcd(nx, ny);
                    if (g <= 1 || g >= std::min(nx, ny)) continue;
                    changed = mark_defect(motif.edge[i]) || changed;
                    changed = mark_defect(motif.edge[j]) || changed;
                }
            }
        }

        std::unordered_map<Coord, std::set<std::string>, CoordHash> atom_witnesses;
        for (const auto& motif : motifs) {
            if (motif.edge.size() < 3) continue;
            std::vector<Coord> unresolved;
            for (const auto& coord : motif.edge) {
                if (get_label(coord) == U_LABEL) unresolved.push_back(coord);
            }
            if (unresolved.size() != 1) continue;
            bool rest_defect = true;
            for (const auto& coord : motif.edge) {
                if (coord == unresolved[0]) continue;
                if (get_label(coord) != D_LABEL) {
                    rest_defect = false;
                    break;
                }
            }
            if (rest_defect) atom_witnesses[unresolved[0]].insert(motif_family(motif.kind));
        }
        for (const auto& [coord, families] : atom_witnesses) {
            if (families.size() >= 2) changed = mark_atom(coord) || changed;
        }

        for (const auto& [n, fiber] : core_by_norm) {
            if (fiber.size() != 2) continue;
            bool any_defect = false;
            bool all_primitive = true;
            for (const auto& coord : fiber) {
                any_defect = any_defect || get_label(coord) == D_LABEL;
                all_primitive = all_primitive && primitive_node(coord);
            }
            if (any_defect || !all_primitive) continue;
            for (const auto& coord : fiber) changed = mark_atom(coord) || changed;
        }

        ++rounds;
        if (!changed) break;
    }

    std::unordered_map<Coord, char, CoordHash> core_labels;
    core_labels.reserve(core.size());
    for (const auto& [coord, node] : core) core_labels[coord] = get_label(coord);
    return ClassifyResult{std::move(core), std::move(core_labels), rounds};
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

TargetResult classify_target(
    std::uint64_t target,
    int start_radius,
    int max_radius,
    int patch_depth
) {
    TargetResult last;
    last.target = target;
    last.missing = true;
    std::vector<int> offsets = {1, -1, 0};
    for (int radius = start_radius; radius <= max_radius; radius *= 2) {
        for (int offset : offsets) {
            auto center = static_cast<std::uint64_t>(static_cast<long long>(target) + offset);
            auto result = classify(center - radius, static_cast<std::uint64_t>(2 * radius + 1), patch_depth);
            TargetResult current;
            current.target = target;
            current.radius = radius;
            current.offset = offset;
            current.missing = false;
            for (const auto& [coord, node] : result.core) {
                if (node.n != target) continue;
                ++current.reps;
                char label = result.labels.at(coord);
                if (label == A_LABEL) ++current.a_count;
                else if (label == D_LABEL) ++current.d_count;
                else ++current.u_count;
                if (label != U_LABEL && label != truth_label(node)) ++current.wrong;
            }
            if (current.reps == 0) continue;
            last = current;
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
    int mr_repeat = 1000;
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
        else if (arg == "--mr-repeat") mr_repeat = std::stoi(next());
    }

    auto targets = sample_visible_norms(start, span, count);
    auto t0 = std::chrono::steady_clock::now();
    std::vector<TargetResult> results;
    results.reserve(targets.size());
    for (auto target : targets) results.push_back(classify_target(target, radius, max_radius, patch_depth));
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
    }
    auto result = classify_target(target, radius, max_radius, patch_depth);
    if (result.missing) {
        std::cout << "target " << target << " missing\n";
        return;
    }
    std::cout << "target " << target << " radius " << result.radius << " offset " << result.offset
              << " reps " << result.reps << " A " << result.a_count << " D " << result.d_count
              << " U " << result.u_count << " wrong " << result.wrong << "\n";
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
              << "  " << argv[0] << " --bench-singles [--start N] [--span N] [--count N]\n"
              << "  " << argv[0] << " --target N [--context-radius 20] [--max-radius 160]\n";
    return 2;
}
