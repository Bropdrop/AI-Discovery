# Independent retrieval of the evidence package

The public retrieval check downloads each asset by its immutable GitHub commit URL with an anonymous HTTP request. It verifies SHA-256, reconstructs the source tree from the complete Git bundle, tests both ZIPs and compares every archived file with the Git source checkout. Both ZIP manifests must cover every payload other than their own bytes. The UTC receipt records the exact source and packaging commits, sizes, file counts and stable download URLs. [Retrieval receipt](public-retrieval.json) · [Verification program](verify_public.py) · [Release manifests](../../releases/v0.3.0-rc.1/README.md)

From a Git clone containing the retrieval receipt, run the following from the repository root. Python 3.11 or later and Git are sufficient.

```sh
packaging=$(python3 -c 'import json; print(json.load(open("reviews/v0.3.0-rc.1/public-retrieval.json"))["packaging_commit"])')
python3 -I reviews/v0.3.0-rc.1/verify_public.py "$packaging" --receipt /tmp/discovery-v-retrieval.json
```

To reproduce the Lean verification, use the release instructions. Those checks start from a clean object directory; the retrieval check verifies the distributed bytes and Git history. [Formal reproduction](../../releases/v0.3.0-rc.1/README.md)
