.PHONY: build update pdf

PDF_BUILD ?= /private/tmp/fpl-manuscript-build

build:
	lake build

update:
	lake update

pdf:
	$(MAKE) -C papers/no-free-parameters pdf BUILD_DIR="$(PDF_BUILD)"
