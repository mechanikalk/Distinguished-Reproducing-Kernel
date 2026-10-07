.PHONY: check lean sources candidates matrices

check: sources lean candidates matrices

sources:
	python3 scripts/verify_sources.py

lean:
	lake build
	python3 scripts/check_lean_axioms.py

candidates:
	python3 scripts/check_ball_family.py
	python3 scripts/check_symmetric_candidates.py

matrices:
	python3 scripts/check_matrix_examples.py
	python3 scripts/check_carried_anchor_transport.py
