# Scope of verification

The manuscript gives proofs of the field theorem, the extension with digit errors and the finite decomposition used in those proofs. The general arithmetic inputs and the separate independence result for distinct multiplicatively independent bases are listed in the [source guide](../sources/README.md).

## Independent review

On 22 December 2026 a separate AI reviewer checked the mathematics and exposition of the eleven-page draft, including Appendix A, and found no proof gap subject to the external results. The reviewer checked the relevant theorem statements, independently tested finite calculations and reproduced the PDF and archive. The review did not replay the upstream Lean proofs.

The final independent review on 22 December 2026 covered the [twelve-page manuscript](https://github.com/twinheterodox/diophantine-approximation/blob/9f4092ecfde9b0cee1c78cc6572ed172e95c2a26/curve-periods-and-digits/output/pdf/curve-periods-and-digits.pdf) before the Lean section was added. It confirmed the finite-prefix criterion in Theorem 3(i) and Corollary 4, the logarithmic lower bound on digit changes in Section 2.1, the uniform bounds in Appendix A and the comparison with de Jesús. The reviewer found no mathematical gaps assuming the cited theorems and no outstanding exposition issues.

Two clean builds reproduced that draft’s PDF and verification archive byte for byte. The reviewer reproduced the earlier independent checks and tested the new distance estimates through word length 512 for five choices of $C$. Additional checks covered 62,955 block orders on 160 padded words and the appendix inequalities for $21\le n\le 21{,}020$. The final review accepted the cited theorems without replaying the upstream Lean proofs.

The [check program](../checks/check.py) tests finite examples and identities. The [build record](../paper/build-record.json) identifies the files used to check reproducibility.

## Lean verification

The [Lean guide](https://github.com/twinheterodox/diophantine-approximation/blob/b483026a2efda8332c053d5797cc37fdaab926c7/curve-periods-and-digits/lean/README.md) maps ten conditional statements to the manuscript. The two manuscript reviews preceded this work. The guide records the hypotheses for each theorem and the results outside scope. The correspondence between the statements and the paper is self-assessed.

The strict Lean 4.36.0 build passed. Each target used only the axioms `propext`, `Classical.choice` and `Quot.sound`. Comparator checked the statements against the proofs. Lean, nanoda and con-ron accepted the proof exports on two machines with identical input manifests and export hashes. These checks establish the implications under the assumptions in the guide. The external results remain hypotheses.
