# Authorship and AI assistance

**Researcher and repository maintainer: James Liu**
([jamesliuai](https://github.com/jamesliuai)).

James Liu directed this research project, requested its verification and
publication, and is the human point of contact for the work. The proof,
formalization, computational exploration, and explanatory material were
developed with substantial assistance from OpenAI AI agents through Codex.
This attribution does not imply that James manually derived or checked every
argument or line of Lean code.

## Contributions and provenance

- **Human direction and publication:** James Liu selected and directed the
  work and requested the repository and accompanying public research record.
- **AI-assisted research and implementation:** Codex agents explored the
  recurrence, wrote search programs, developed proof arguments, implemented
  the Lean formalization, and drafted mathematical explanations.
- **Automated review:** the archived records identify separate agent roles,
  including `cyclic_theory`, `perturbation_search`, and `sat_search`, and a
  later separate statement and proof audit. Their degree of independence is
  described in the reports. These are AI reviews, not external human peer
  review or independently discovered proofs.
- **Mechanical checking:** Lean checked the formal declarations. The archived
  Comparator run compared a separately stated challenge, checked axiom
  dependencies, and replayed proofs through Lean and Nanoda, using the
  documented macOS adaptations.

The retained research files do not establish exact model identifiers or
versions for every historical agent run, or a complete prompt and cost log.
Those details are therefore recorded as unavailable rather than inferred.
The repository is an artifact and verification archive, not a complete
transcript of AI interactions.

## Sources and acknowledgments

The original conjecture and subtraction-game setting are due to István
Miklós and Logan Post, in [*Superpolynomial period lengths of the winning
positions in the subtraction game*](https://arxiv.org/abs/2312.02426v1).
They are credited as the source authors, not as contributors to this proof.
No endorsement by them is claimed.

The formalization uses Lean and Mathlib. Verification also benefited from
Comparator, lean4export, lean4checker, and Nanoda. Upstream dependencies retain
their own licenses; they are fetched at pinned revisions and are not vendored
as original work. The MIT license at the repository root covers this project's
original code and accompanying documentation.

## Scope of credit and review

The formal result and the evidence supporting it are available for scrutiny.
The repository does not certify novelty, historical priority, journal
acceptance, or approval by the original conjecture's authors. The publication
date identifies this repository release; it is not a reconstruction of the
first discovery time. See [PUBLICATION.md](PUBLICATION.md) for the exact
snapshot and remaining publication steps.

## Palomar migration

At James Liu's request, an OpenAI Codex agent performed the migration from the
published Lean 4.19 development to Lean 4.35.0-rc2, updated module visibility
and library APIs, maintained the original theorem signatures, corrected the
metadata, and prepared automated verification and submission materials.
The migration's changes and mechanical evidence are recorded in Git and CI.
This work does not add an independent human mathematical review. The precise
model build identifier, token cost, and complete interaction transcript are
not included in the repository. Historical AI provenance remains as stated
above; no missing historical information has been inferred.
