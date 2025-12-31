# Coq Makefile for zkir-crypto

.PHONY: all clean install

all: Makefile.coq
	@$(MAKE) -f Makefile.coq

Makefile.coq: _CoqProject
	coq_makefile -f _CoqProject -o Makefile.coq

clean: Makefile.coq
	@$(MAKE) -f Makefile.coq clean
	rm -f Makefile.coq Makefile.coq.conf

install: Makefile.coq
	@$(MAKE) -f Makefile.coq install

.PHONY: hello
hello:
	@echo "zkir-crypto Coq build system"
	@echo "Commands:"
	@echo "  make all     - Build all theories"
	@echo "  make clean   - Clean build artifacts"
	@echo "  make install - Install library"
