# Algebraic reference snapshot

Copied from `fpl/algebraic` on September 18, 2026. Original content is preserved
byte-for-byte except omitted caches and generated TeX intermediates; see
[the manifest](../docs/source-manifest.json).

Entry points:

- [CH² manuscript](tex/main.tex) and [PDF](tex/main.pdf).
- [CP² manuscript](cp2/tex/main.tex) and [PDF](cp2/tex/main.pdf).
- [Compact-dual invariants](compact-dual-invariants/tex/main.tex) and
  [PDF](compact-dual-invariants/tex/main.pdf).
- [Historical overview](README.md), [claim table](claims.md), and [Lean map](lean.md).

The existing `formalization/` sources are preserved reference material. Their
old verification claims have not been revalidated in v2. The application chain
`Stage4FPLBoundaryBridge` → `Stage5SourceTheoremTarget` →
`Stage6SourceCertificatePacket` depends on legacy Drk modules outside v2.
The new Lake target imports none of these files. Independently review and
port useful geometry results as the paper sequence needs them.
