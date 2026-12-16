# Arithmetic on contact rows

The root theorem is `ah_arithmetic`. Its only proof argument is the condition `Concise.ContactInput.rows Q`. Read `source/ReturnRowInput.lean` for that formula and `statements.txt` for the exported theorem. The input describes simultaneous constraints on contacts and motions. It contains no scalars, field laws, operations on numbers or equality of point names.

Addition uses admissible shifts. Multiplication reads a paired motion at the unit and at the input, with a separate zero case. The inverse of the partner gives the involution. Results are single-valued up to agreement of contact rows. The theorem proves commutative field laws in relational form. The choice of a unit comes from the marked witnesses. It does not show a unique physical scale or identify the field with the complex numbers.

Unpack a trusted copy and run `python3 -B run.py /absolute/path/to/lean` with the build in `compiler.txt`. The checker compares the elaborated input to its stored body and replays only the declarations reached by the theorem in an empty Lean kernel at trust level zero. It checks the dependency graph and rejects a corrupt proof. The source excerpts support inspection. Building the source from scratch requires the upstream modules in the larger project.
