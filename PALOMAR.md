# Palomar submission preparation

This is a technical preparation record, not a registration. The intended
submission is a new entry for the unrestricted Miklós–Post quadratic period
conjecture. Personal authorization, authentication, and final public
registration require James Liu's separate review and approval.

## Submission fields

| Field | Prepared value |
|---|---|
| Repository | `jamesliuai/miklos-post-quadratic-period` |
| Commit | The full 40-character SHA of the final green submission commit; copy it from the delivered review packet or `git rev-parse HEAD` after checking out that commit. |
| Comparator configuration | `comparator.json` |
| Project directory | Leave blank (repository root). |
| Formalization metadata | Leave blank (defaults to root `formalization.yaml`). |
| Existing Palomar ID | Leave blank for a new entry; check the registry again before intake. |
| Relationship to the formalization | Awaiting personal confirmation. The repository records James Liu as researcher and responsible maintainer; the submitter must personally confirm the applicable declaration. |
| Approval evidence | Leave blank unless the submitter uses approval from another responsible person and chooses to supply accurate evidence. |
| Notes (optional) | Suggested text below. |

Suggested notes:

> This submission migrates the preserved v1.0.0 research release to Lean
> 4.35.0-rc2 with matching pinned Mathlib. Both compared theorem signatures
> are unchanged from that release. The first theorem states the unrestricted
> strict least-positive-eventual-period bound with the joint gcd hypothesis;
> the second realizes every binary seed. The source paper poses Conjecture 4;
> the proof was developed in this repository with substantial OpenAI Codex
> assistance. AUTHORSHIP.md explains the human direction, AI contributions,
> missing historical model/prompt/cost details, and absence of external human
> peer review. Historical verification logs concern Lean 4.19; current CI
> artifacts are keyed to the submitted SHA. No novelty certification or prior
> Palomar approval is claimed.

The title, description, authors, maintainer, MIT license, classifications
(`math.CO`; `91A46`, `03B35`), source relationships, AI use, fidelity, and review
limits are in `formalization.yaml`. This repository is the substantive proof
development, not a wrapper around an undisclosed proof repository. The new
proof is classified as original; the paper that posed the conjecture is
credited as background, and the release's proof note is pinned separately.

## Checks and immutable references

- Original release commit: `6674abe8cbaf5a80036ffbd2b8667e29df43e802`.
- Original annotated tag object: `8a01634ad7a6c57c1d3e841f9a2cf6f832363c17`.
- Official starter: `PalomarRegistry/PalomarTemplate` at
  `2891de4c48955af824969a263d31b25e7a9a1406`.
- Official verifier consulted: `PalomarRegistry/PalomarSubmission` at
  `351a8fde2398f75215fc3e4ada37061d0ef4f151`.
- Formalization schema: `mathlib-initiative/formalization.yaml` at
  `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`.
- Lean: `leanprover/lean4:v4.35.0-rc2`.
- Mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

See `VERIFYING.md` for proof, axiom, dependency, source, signature, metadata,
license, and official Comparator reproduction. A passing preparation run does
not promise a favorable editorial decision. The scientific claim and the
evidence remain available for scrutiny.

## Personal steps still required

Review the exact commit, metadata, and notes. Confirm the authorization
relationship, then use https://submit.palomar-registry.org/ and complete the
required repository-write authentication. Agents should follow the documented
HTTPS protocol at https://submit.palomar-registry.org/llms.txt rather than
automating the form. No authentication challenge, verification tag, or gist
has been created by this preparation.

Keep the private status link. When Palomar finishes its mechanical and
editorial checks, review the actual report and any requested changes. Final
registration is a separate public-publication decision requiring approval of
that report. Technical preparation does not authorize that decision.
