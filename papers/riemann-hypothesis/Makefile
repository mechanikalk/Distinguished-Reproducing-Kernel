LATEXMK ?= latexmk
BUILD_DIR ?= $(CURDIR)/.build
NAME := Kernel_Derived_Casimir_Intertwiner
SOURCE := main-casimir-boundary-intertwiner.tex

.PHONY: all pdf casimir
all: casimir

pdf: casimir

casimir:
	mkdir -p "$(BUILD_DIR)" pdf
	cd tex && LC_ALL=C LANG=C $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$(BUILD_DIR)" -jobname=$(NAME) $(SOURCE)
	cp "$(BUILD_DIR)/$(NAME).pdf" "pdf/$(NAME).pdf"

PYTHON ?= python3
.PHONY: check-casimir
check-casimir:
	cd scripts && $(PYTHON) -B -m unittest -v test_casimir_boundary_transport
