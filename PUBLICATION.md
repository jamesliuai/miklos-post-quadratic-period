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

## Palomar compatibility

The [current submission instructions](https://palomar-registry.org/how-to-submit),
consulted on 2026-11-28, require a public full-commit snapshot, Challenge and
Solution modules, Comparator configuration, formalization metadata, a license,
and pinned dependencies. This repository supplies those artifacts.

**This Lean 4.19 snapshot is not yet ready for current Palomar intake.** The
current rules also require a supported Lean version and the new `module`
header format in every regular Lean source, including archived sources.
The verified sources here use the older format. A future submission must
migrate to a supported release, update imports and visibility, address archived
fixtures, and rerun the proof and current Comparator workflow. The historical
macOS check must not be represented as a current Palomar verification.

`formalization.yaml` documents the present state and the known limitations.
Preserve this publication snapshot when doing a migration; publish any
migration as a separate commit or release with its own verification record.
