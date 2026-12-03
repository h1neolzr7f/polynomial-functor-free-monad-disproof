.PHONY: verify prior-art paper audit all

verify:
	python3 scripts/01_verify_artifact.py lean/mo-441514.lean lean/OMAStatements/S_mo_441514.lean reports/verification_report.json

prior-art:
	python3 scripts/02_prior_art_audit.py --problem-id mo-441514 --out reports/prior_art_report.json

paper:
	python3 scripts/04_build_paper.py paper/main.tex

audit:
	python3 scripts/03_review_harness.py .

all: verify paper audit
