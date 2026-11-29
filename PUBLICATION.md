# Publication record and next steps

Repository: <https://github.com/jamesliuai/miklos-post-quadratic-period>

Researcher and maintainer: **James Liu**. See [AUTHORSHIP.md](AUTHORSHIP.md)
for the human contribution, AI assistance, and review disclosures.

## Initial publication snapshot

Version `1.0.0`, dated **2026-11-28** (America/Los_Angeles), publishes the
complete Lean development, mathematical notes, verification evidence, and
exploratory source and data archive. The conventional tag is `v1.0.0`.

The release identifies the full commit SHA and provides a source archive with
its SHA-256 checksum. A tag is a convenient label; the full commit SHA is the
exact source identifier. Obtain it with:

```sh
git rev-parse 'v1.0.0^{commit}'
git show --no-patch --format=fuller v1.0.0
```

[CITATION.cff](CITATION.cff) supplies machine-readable author and citation
information. Cite the version and full SHA, and add a DOI only after a DOI has
actually been issued. Historical verification logs retain the source hashes
and local timestamps from their original runs. These timestamps are evidence
of recorded activity, not an independent certification of priority.

## External registration and review

This repository publication does not itself create a Zenodo DOI, Palomar
registration, arXiv submission, or journal review. No such identifiers or
endorsements are claimed here.

The next publication steps described in the project brief are to archive a
fixed release with Zenodo, pursue independent registration, prepare an arXiv
paper, and seek expert mathematical review. The existing research note is
[general_proof.md](general_proof.md). Contact with other researchers and
external submissions are separate actions from publishing this repository.

## Palomar preparation migration

The separate `codex/palomar-registration` branch migrates the source to Lean
4.35.0-rc2 with matching, pinned Mathlib. The v1.0.0 annotated tag object
`8a01634ad7a6c57c1d3e841f9a2cf6f832363c17`, its source commit
`6674abe8cbaf5a80036ffbd2b8667e29df43e802`, release description, and assets
are preserved. No release is replaced and no tag is moved.

The original archived Lean fixture copies are not active source in the
migration snapshot. Their exact bytes and old environment are accessible in
[v1.0.0](https://github.com/jamesliuai/miklos-post-quadratic-period/tree/6674abe8cbaf5a80036ffbd2b8667e29df43e802/results).
Historical logs and source hashes are retained without being relabeled as
verification of the new sources. To rerun those historical scripts, check out
the original commit.

Current verification, provenance, and personal submission steps are described
in [VERIFYING.md](VERIFYING.md) and [PALOMAR.md](PALOMAR.md). This is technical
preparation; no Palomar editorial review or registration is claimed.
