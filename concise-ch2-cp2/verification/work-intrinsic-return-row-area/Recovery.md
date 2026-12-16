# Computing the two readings and checking their return

Unpack Recovery.zip. Run `python3 -B run.py /path/to/lean` using the exact build in compiler.txt. Python and the indicated Lean toolchain suffice. The runner verifies hashes, both input definitions, rejection of a corrupted proof, the proof terms in an empty kernel at trust level zero and the dependency graph.

The 849 declarations include 670 theorems. Start with rax_raw and rax_readings in statements.txt. The sole proof premise of each is rows Q. The selected mark is shared by the two readings. Both are characterized by observe and have values unique up to equality of contact rows. Comparing against independent powers forces each exponent to equal the maximum number of strict contact cuts, which is three.

The kernel checks that any theorem in this subset can be recorded at arbitrary finite depth under the corresponding solution hypotheses. Those conditional records preserve proof requirements. Exact contact return by itself does not specify the observation rule. This subset contains no closed model or historical comparison. The included sources aid reading. Replay uses proof terms and two freshly elaborated relational definitions.
