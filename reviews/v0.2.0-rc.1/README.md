# Public retrieval of v0.2.0-rc.1

An anonymous HTTPS Git clone and direct HTTPS downloads reproduced packaging commit `4814b5dd3695853711bb928e9b142ecc874c1066`. Both release manifests passed. The extracted evidence ZIP and a new clone of the downloaded Git bundle matched file by file for all 276 source files. The separate Lean ZIP matched the source project byte for byte. The PDF, all three archives, their original sizes and digests are recorded in the receipt. [Download receipts](public-retrieval.json) · [Packaging manifest](../../releases/v0.2.0-rc.1/ASSETS.sha256)

Git 2.56.1 also regenerated all three binary archives from a fresh clone of the bundle. Each matched its original SHA-256. With the restored source checkout on branch `review/governed-discovery-v0.2.0-rc.1` at `c6469a68c73e4de0aeca66567104b19ca438c00a`, run the following from its root. The standalone archive is exported from a Git tree, so its recorded archive timestamp is supplied explicitly.

```sh
git archive --format=zip --prefix=AI-Discovery-v0.2.0-rc.1/ HEAD > ../research.zip
git bundle create ../research.bundle refs/heads/review/governed-discovery-v0.2.0-rc.1
git archive --format=zip --mtime='2026-11-28T01:52:44Z' --prefix=A186997-Lean-v0.2.0-rc.1/ HEAD:publications/a186997/formal-package > ../lean.zip
sha256sum ../research.zip ../research.bundle ../lean.zip
```

The directly downloaded standalone project received a further clean compilation, transitive axiom audit and independent Lean replay with the same pinned external dependencies. [Standalone public replay](standalone-public-replay.txt)
