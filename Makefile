SHELL = /bin/sh
.PHONY: paper check verify lean

paper:
	@set -eu; cd paper; out=$$(mktemp -d); \
	for pass in 1 2 3; do \
	  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$$out" main.tex > "$$out/pass.log" || { tail -40 "$$out/pass.log"; exit 1; }; \
	done; \
	grep -E "Warning|Overfull|Underfull|Output written" "$$out/main.log" || true; \
	cp "$$out/main.pdf" main.pdf; \
	rm -f "$$out"/main.* "$$out/pass.log"; rmdir "$$out" 2>/dev/null || true

check:
	@cd verification && sh check.sh

verify:
	@shasum -a 256 -c MANIFEST.sha256

lean:
	@mkdir -p build
	cd lean && lake exe cache get && bash scripts/build.sh HadamardRecovery
	cd lean && lake env lean HadamardRecoveryAudit.lean | grep . > ../build/lean-axioms.txt
	cmp build/lean-axioms.txt evidence/lean-axioms.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms.txt"
