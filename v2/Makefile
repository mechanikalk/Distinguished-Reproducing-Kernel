.PHONY: check check-fresh lean lean-fresh checker-tests sources candidates candidate-tests matrices

check: sources lean candidates matrices candidate-tests

check-fresh: sources lean-fresh candidates matrices
	python3 scripts/check_candidate_tests.py --require-lean-audit
	python3 scripts/test_candidate_tests.py

sources:
	python3 scripts/verify_sources.py

lean:
	lake build
	python3 scripts/check_lean_axioms.py

lean-fresh:
	lake build
	python3 scripts/check_lean_axioms.py --fresh

checker-tests:
	python3 scripts/test_lean_check_runner.py
	python3 scripts/test_incremental_lean_checks.py --integration

candidates:
	python3 scripts/check_ball_family.py
	python3 scripts/check_symmetric_candidates.py

candidate-tests: lean
	python3 scripts/check_candidate_tests.py --require-lean-audit
	python3 scripts/test_candidate_tests.py

matrices:
	python3 scripts/check_matrix_examples.py
	python3 scripts/check_carried_anchor_transport.py
	python3 scripts/check_hyperbolic_boost.py
	python3 scripts/check_arithmetic_gamma_factorization.py
	python3 scripts/check_geometric_conjugation.py
	python3 scripts/check_alternative_returns.py
	python3 scripts/check_cayley_pair_return.py
	python3 scripts/check_joint_dual_response.py
	python3 scripts/check_quaternionic_symmetric_cube.py
	python3 scripts/check_quaternionic_mixed_sectors.py
	python3 scripts/check_quaternionic_evaluation_jets.py
	python3 scripts/check_quaternionic_constant_sections.py
	python3 scripts/check_octonionic_endpoint_gram.py
