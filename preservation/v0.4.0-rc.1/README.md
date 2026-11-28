# Preserved review candidate · v0.4.0-rc.1

Start with the [reviewer brief](REVIEW.md), [BOYD-THEOREM-001 dossier](BOYD-THEOREM-001.md), or [Canadian compute-funding summary](CANADIAN-COMPUTE-SUMMARY.md). Every mathematical result referenced here was present in the previous public candidate. Discovery VII adds preservation, review materials and a dated external-recognition record. [Existing verification evidence](../../studies/discovery-vi/verification/full-replay.txt) · [Attribution records](external/README.md)

| Download | Contents |
|---|---|
| [Lightweight evidence ZIP](../../releases/v0.4.0-rc.1/preservation/Governed-Discovery-Review-v0.4.0-rc.1.zip) | All 920 previously qualified payload paths, plus the preservation dossier, review and funding briefs, and public submission snapshots. |
| [Complete snapshot ZIP](../../releases/v0.4.0-rc.1/preservation/AI-Discovery-Full-Snapshot-v0.4.0-rc.1.zip) | Every tracked file at the preservation source commit, with exact mathematical sources, manuscripts, historical candidate assets and new review materials. |
| [Standalone Git bundle](../../releases/v0.4.0-rc.1/preservation/AI-Discovery-Complete-v0.4.0-rc.1.bundle) | The complete reachable history of the preserved research branch. A fresh empty repository suffices for recovery. |
| [SHA-256 manifests](../../releases/v0.4.0-rc.1/preservation/SHA256SUMS) | Digests of both ZIPs, the bundle, the source-commit file and both file ledgers. [Full tree ledger](../../releases/v0.4.0-rc.1/preservation/SOURCE-FILES.sha256) · [Lightweight ledger](../../releases/v0.4.0-rc.1/preservation/REVIEW-FILES.sha256) |

**Versions.** The frozen proof commit is `f71ced2aa83a14ef4ab9f4292b37ba172761e9e8`. The prior qualified evidence source is `9b28b57bed132bd2c9c75302f54a3043737d09c5`. The original [evidence ZIP](../../releases/v0.4.0-rc.1/Discovery-VI-Evidence-v0.4.0-rc.1.zip) retains SHA-256 `e32eb01ab615e6b7be00d587beeddfb36a248e87cc1acbfb4372e09e0a618fed`. The preservation [SOURCE_COMMIT](../../releases/v0.4.0-rc.1/preservation/SOURCE_COMMIT) identifies the snapshot containing this dossier. Packaging and retrieval receipts follow that commit so the archives can be hashed without self-reference. [Anonymous recovery receipt](PUBLIC-RECOVERY.json)

**Low-compute recovery.** Download the six files named by `SHA256SUMS` and the manifest itself into one directory. Verify the outer digests, clone the bundle, compare its HEAD with `SOURCE_COMMIT`, and verify all file digests in the recovered working tree. No proof compilation is needed for these integrity checks.

```sh
sha256sum -c SHA256SUMS
git clone --branch preserved-research AI-Discovery-Complete-v0.4.0-rc.1.bundle recovered
test "$(git -C recovered rev-parse HEAD)" = "$(cat SOURCE_COMMIT)"
git -C recovered fsck --full --strict
(cd recovered && sha256sum --quiet -c ../SOURCE-FILES.sha256)
```

The portable [archiver](archive.py) can regenerate the source exports with `build SOURCE_SHA --out NEW_DIRECTORY` from a full Git checkout. To repeat the public verification use `verify PACKAGING_SHA --out NEW_DIRECTORY --receipt NEW_RECEIPT.json`. It checks each downloaded asset against the pinned public Git tree, restores the bundle into an empty repository, and matches both ZIPs against the recovered blob IDs, file modes and SHA-256 ledgers. Packaging bytes can vary across Git versions. The published manifest identifies the archived bytes. [Draft review PR](https://github.com/Bropdrop/AI-Discovery/pull/4)
