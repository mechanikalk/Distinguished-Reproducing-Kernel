#!/bin/sh
set -eu
cd "$(dirname "$0")"
for name in ThirdLabTable ThirdLabSymmetry ThirdLabCounter
do
  if ! sh lean.sh -s 131072 -o "$name.olean" "$name.lean" > "$name.out" 2>&1
  then
    cat "$name.out" >&2
    exit 1
  fi
  awk '
    NR==FNR && /^(theorem|def|inductive) / { want[++n]=$2; next }
    NR==FNR { next }
    {
      if (++k > n || $0 !~ ("\\." want[k] "\\047 does not depend on any axioms$")) {
        print "Unexpected report:",$0
        bad=1
      }
    }
    END {
      if (n==0 || k!=n || bad) exit 1
      print FILENAME, k, "declarations with no axiom dependencies"
    }
  ' "$name.lean" "$name.out"
done
