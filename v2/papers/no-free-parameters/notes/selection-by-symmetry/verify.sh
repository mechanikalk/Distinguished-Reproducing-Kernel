#!/bin/sh
# Run from any directory with the v2 project dependencies already compiled.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../../../.."
exec lake env lean -DwarningAsError=true "$here/Check.lean"
