.PHONY: check lean core foundation

check:
	python3 scripts/check_concise.py

lean:
	lake --rehash --wfail build Concise

core:
	python3 scripts/check_cubic_core.py

foundation:
	python3 scripts/check_foundation_core.py
