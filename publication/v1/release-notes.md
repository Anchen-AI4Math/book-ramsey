# V1 author-review handoff

This is the historical handoff for commit bb4c68b. The subsequent AI Track version includes the confirmed author, affiliation and contribution statement and links the GitHub repository and proof data.

**Version** v1-review.1. **Target** anchen-ai4math/book-ramsey. **Base** 09358fc74ac406fa5170679dc9298ba1522bcd1b. **Review branch** publication/v1-independent-audit. The local branch tip and the delivered Git bundle identify the exact revision. The earlier root-level status and theorem-dependency files describe the base checkpoint through the order-26 proof. Use the V1 audit and sources for the order-25 result.

## Contents and citation

Read paper.pdf and audit-report.md first. The source builds with Tectonic 0.15.0 by running `tectonic publication/v1/paper.tex` from the repository root. The BibTeX database is references.bib. Computational-results.csv contains the case-level ledger with run IDs, file digests and measurement definitions. Reproducibility.md indexes the proof archive by content, commits and relative paths. The reviewer kit includes order25-evidence.zip at its root. Standard Git hosts cannot store this 254 MB file as an ordinary Git blob. The archive is supplied separately from the Git history in the kit.

For a prepublication citation use “Yuxuan Xu (provisional author), The exact book Ramsey number R(B₃,B₁₀)=25, V1 author-review draft, 9 December 2026,” with the review commit and the order-25 archive SHA-256 from reproducibility.md. Cite both the versioned checker and proof archive for computational results. For public deposit the author must replace the review reference with an authorized persistent identifier. No DOI has been assigned. The full paper abstract is available for arXiv or journal metadata; zenodo-metadata.json is a draft of the deposit metadata. Use math.CO for arXiv subject classification if selected by the author.

## Review milestones

- [x] Matched the book definition and attribution against the official problem record and recent literature.
- [x] Checked the 24-vertex graph and both upper-bound branches, and identified the independent 26-vertex consistency check.
- [x] Distinguished historical UNKNOWN attempts from refuted replacements. Regenerated 19 leaf formulas missing from the top-level regeneration path.
- [x] Rebuilt the class-7 incidence catalogue and matched its JSON against the archived object.
- [x] Prepared English mathematical sections, worked through the simulated referee's graph-to-clause objections, compiled the paper and inspected the PDF.
- [ ] Author proof review, wording, authorship, affiliation, rights and venue decisions.
- [ ] Open the GitHub review PR when the project's GitHub publication setting permits it. Intended destination is the organization repository above; no journal, preprint or DOI deposit has been initiated.

## Suggested PR body

This change adds a V1 author-review manuscript for the exact book Ramsey number at (3,10), a scoped independent audit, bibliography, case ledger, and offline rebuilds. The proof uses a previously known lower bound and a general order-25 exclusion. The order-26 certificate is a separate check. The review kit includes all inputs for certificate replay. Please review the mathematical reductions, the human-authorship declarations and the release rights before external distribution.

The internal swarm board rejected posting from this independent review chat because the chat is outside its roster. The versioned checklist and audit serve as the handoff for the owning project team.
