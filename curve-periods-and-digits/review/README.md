# Scope of verification

The manuscript gives proofs of the field theorem, the extension with digit errors and the finite decomposition used in those proofs. The general arithmetic inputs and the separate independence result for distinct multiplicatively independent bases are listed in the [source guide](../sources/README.md).

## Independent review

On 22 December 2026 a separate AI reviewer checked the mathematics and exposition of the eleven-page draft, including Appendix A, and found no proof gap subject to the external results. The reviewer checked the relevant theorem statements, independently tested finite calculations and reproduced the PDF and archive. The review did not replay the upstream Lean proofs.

The final independent review on 22 December 2026 covered the revised twelve-page manuscript. It confirmed the finite-prefix criterion in Theorem 3(i) and Corollary 4, the logarithmic lower bound on digit changes in Section 2.1, the uniform bounds in Appendix A and the comparison with de Jesús. The reviewer found no mathematical gaps assuming the cited theorems and no outstanding exposition issues.

Two clean builds reproduced the final PDF and verification archive byte for byte. The reviewer reproduced the earlier independent checks and tested the new distance estimates through word length 512 for five choices of $C$. Additional checks covered 62,955 block orders on 160 padded words and the appendix inequalities for $21\le n\le 21{,}020$. The final review accepted the cited theorems without replaying the upstream Lean proofs.

The [check program](../checks/check.py) tests finite examples and identities. The [build record](../paper/build-record.json) identifies the files used to check reproducibility. The proofs in this paper have not been formalized.
