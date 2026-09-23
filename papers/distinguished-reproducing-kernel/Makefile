LATEXMK ?= latexmk
BUILD_DIR ?= $(CURDIR)/.build
NAME := distinguished_reproducing_kernel
SOURCE := main.tex

.PHONY: all pdf 
all: pdf

pdf:
	mkdir -p "$(BUILD_DIR)" pdf
	cd tex && LC_ALL=C LANG=C $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$(BUILD_DIR)" -jobname=$(NAME) $(SOURCE)
	cp "$(BUILD_DIR)/$(NAME).pdf" "pdf/$(NAME).pdf"
