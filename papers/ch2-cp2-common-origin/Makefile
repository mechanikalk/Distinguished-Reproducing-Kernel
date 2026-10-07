LATEXMK ?= latexmk
PYTHON ?= python3
BUILD_DIR ?= $(CURDIR)/tmp/pdfs/build
NAME := ch2-cp2-common-origin

.PHONY: all pdf check
all: pdf

pdf:
	mkdir -p "$(BUILD_DIR)" output/pdf
	cd tex && LC_ALL=C LANG=C $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$(BUILD_DIR)" -jobname=$(NAME) main.tex
	cp "$(BUILD_DIR)/$(NAME).pdf" "output/pdf/$(NAME).pdf"

check:
	$(PYTHON) verification/check_algebra.py
	$(PYTHON) verification/check_generators.py
