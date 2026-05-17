.PHONY: build update pdf

PDF_BUILD ?= /private/tmp/fpl-manuscript-build

build:
	lake build

update:
	lake update

pdf:
	mkdir -p $(PDF_BUILD)
	pdflatex -interaction=nonstopmode -halt-on-error -jobname=no-free-parameters-unified -output-directory=$(PDF_BUILD) papers/no-free-parameters/tex/no-free-parameters.tex
	pdflatex -interaction=nonstopmode -halt-on-error -jobname=no-free-parameters-unified -output-directory=$(PDF_BUILD) papers/no-free-parameters/tex/no-free-parameters.tex
	cp -R $(PDF_BUILD)/no-free-parameters-unified.pdf papers/no-free-parameters/pdf/no-free-parameters-unified.pdf
