all: Makefile.coq
	$(MAKE) -f Makefile.coq

clean: Makefile.coq
	$(MAKE) -f Makefile.coq clean
	rm -f Makefile.coq Makefile.coq.conf

validate: all
	@echo "Running coqchk on compiled files..."
	@for vo in *.vo; do \
		mod=$$(basename $$vo .vo); \
		echo "  coqchk mm.$$mod"; \
		coqchk -Q . mm mm.$$mod 2>&1 || exit 1; \
	done
	@echo "All modules validated."

.PHONY: all clean validate

Makefile.coq: _CoqProject
	coq_makefile -o Makefile.coq -f _CoqProject
