LATEXMK ?= latexmk
NAME := No_Free_Parameters_Fixed_Point_Law_Proposed_Revision

.PHONY: all pdf
all: pdf

pdf:
	mkdir -p build
	LC_ALL=C LANG=C $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=build -jobname=$(NAME) main.tex
	cp build/$(NAME).pdf $(NAME).pdf
