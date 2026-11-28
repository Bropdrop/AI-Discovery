# Public retrieval qualification

The verifier uses anonymous read-only HTTPS. It checks the two downloadable assets and all ledgers against GitHub at a specified packaging commit. It then compares every ZIP payload byte with the corresponding Git blob and restores the source commit from the incremental bundle in a fresh repository initially containing only the PR #3 baseline. Previous files must retain their original Git mode and object ID.

The completed receipt includes UTC start and finish times, exact URLs, checksums, the recovered Git tree and evidence counts. It is issued after the source and asset snapshots. [Public receipt](public-retrieval.json) · [Verifier](verify_public.py) · [Release guide](../../releases/v0.4.0-rc.1/README.md)

```sh
python3 -I -B reviews/v0.4.0-rc.1/verify_public.py PACKAGING_COMMIT \
  --receipt /tmp/discovery-vi-retrieval.json --artifacts /tmp/discovery-vi-downloads
```

This check establishes public byte retrieval and Git restoration. Mathematical qualification is recorded in the separate [kernel transcript](../../studies/discovery-vi/verification/full-replay.txt) and [claim registry](../../registry/discovery-vi.md).
