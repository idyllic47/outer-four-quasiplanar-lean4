PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: outer_four_quasiplanar.pdf

outer_four_quasiplanar.pdf: outer_four_quasiplanar.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) outer_four_quasiplanar.aux outer_four_quasiplanar.log outer_four_quasiplanar.out outer_four_quasiplanar.toc outer_four_quasiplanar.fls outer_four_quasiplanar.fdb_latexmk outer_four_quasiplanar.synctex.gz
