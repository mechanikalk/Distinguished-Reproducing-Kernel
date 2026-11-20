.PHONY: check pdf

check:
	python3 scripts/check.py

pdf:
	mkdir -p output/pdf
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../output/pdf -jobname=yang-mills-revised -cd paper/main.tex
