PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := odd-lollipop-dumbbell-resistance-diameter-minimax.pdf

.PHONY: all check figures pdf lean sums verify-sums clean

all: check figures pdf

check: results/certify_c99.txt results/verify_py.txt

results/certify_c99.txt: code/certify_odd_lollipop.c code/run_c99.sh
	@mkdir -p results
	bash code/run_c99.sh > $@
	@tail -n 1 $@

results/verify_py.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/OddLollipopMinimax lean/OddLollipopMinimax.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
