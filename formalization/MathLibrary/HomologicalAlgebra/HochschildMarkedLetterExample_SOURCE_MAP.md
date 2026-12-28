# The actual marked-letter compression of y[xxy]

- Exact source: [books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md:87–91](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md#L87-L91), SHA256 `7759858da3f848885eadc2f48a7f2dd49166f1d51ab184e0086dbe85a3430bf0`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:924–928](../../../books/homological-algebra/SOLUTIONS.md#L924-L928), SHA256 `ec784481fe37d22ee86e784b615e38e0c674dab87e99cd0d8d01483d51cb699d`.
- Fixed Git revision: `b51c9778a84c1a4f5822a40f815f817315316274`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 46–63: `0161e36ef30410b83d63edba935b4029d438f6756e647827857fc3513a35be9f`.
- Published direct/transitive dependencies exact SHA: TensorAlgebraHochschildOne `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`, TensorAlgebraHochschildZero `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`, FreeAlgebraWordCutResolution `d6d51f005c124be2cd456c294985a2580df925f0cfe349e905cafd7703cd727b`.

## Mathematical scope

原题87–91、配对解答924–928及标记比较公式26.5的语境46–63在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。A 是真实 FreeAlgebra k Bool，x=false,y=true，B 取已证真实乘法词基。chain 是真正正规化一次 bar 链 A⊗(A/k·1) 的 y[xxy]。compression 就是已发表真实正规化链压缩映射；通过既有递归 marks 的实际三次展开，compression_value 直接计算像为 xyy⊗x、yyx⊗x、yxx⊗y 三项的和。attach 和 rotate 为真实线性映射，分别把标记字母接在右端和前端；marked_boundary_formula 逐基向量证明 attach−rotate 恰是原实际小复形边界。attached_words 和 rotated_words 各自明确计算三个普通词的和，分别为 xyyx+yyxx+yxxy 及 xxyy+xyyx+yyxx；direct_boundary 直接从这两个和作抵消，余 yxxy−xxyy。original_boundary 则完全从原正规化 bar 一次边界和自由代数实际乘法计算 y·xxy−xxy·y，同样得到 yxxy−xxyy；comparison 比较两个实际映射值。完整的原题及解答。并未把一般命题26.3的双模比较、高次或 Tor-bar 比较计为完整证明，亦未重证已有普遍归约定理。

## Verification

19 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
