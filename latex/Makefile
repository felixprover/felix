.PHONY: all generate check clean

all: generate
	latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error stdlib.tex

generate:
	python3 generate.py

check:
	python3 generate.py --check

clean:
	latexmk -c stdlib.tex
