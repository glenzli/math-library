# Leading arity under genuine tensor-word coordinate conjugation

- Exact source: [books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md:77–81](../../../books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md#L77-L81), SHA256 `93b70a47b3dffff656e7341c5e79e7b645fa3dc84ebb693585d3c72bded64406`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1159–1163](../../../books/homological-algebra/SOLUTIONS.md#L1159-L1163), SHA256 `4e6f7c515648ee26ee14b66cae4b98e16cf77d5e431c2d7d867bf9a558a4998d`.
- Fixed Git revision: `0939ccf840b1c73a63a6f56b784e811b3269b576`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked stem/answer and relevant context byte-identical.
- Definition-context hashes: books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md:7–38: `b1612f9d5ed971124ea620a6b8bee9de45a9e59ffdb9b796de2da6ffec172d43`.
- Dependencies: pinned Mathlib only.

## Mathematical scope

精确原题77–81、配对解答1159–1163及本书实际非空张量词、分块和插入定义7–38与固定Git base、独审R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git及工作树逐字一致。TC 是真实 DirectSum 于非空长度Pos之 PiTensorProduct k (Fin n → W)，不是抽象假设的滤过/词形式；incl/word/projectOne 使用实际直和包含、投影及次数一的 canonical subsingleton 张量等价。blockMap 通过 Mathlib 的真正正长度有序 Composition、连续块 embedding、块指标 Σ 同构和多线性映射复合及张量泛性质，构造实际连续分块映射；blockMap_tprod 给纯张量逐项精确公式。F 是每个正词长所有正分块的有限和经真实 DirectSum.toModule 延拓；F_word 是原题指定的逐块替换再拼接的公式，other_shorter 由正长度合成的唯一全一判据严格证明任何非全一分块缩短词长，ones_term 证明唯一长度保持项确是每个输入施真实线性项 first，F_wordOne 给长度一作用。B 采用同一 Composition 全部连续块与一个标记块的有限求和：标记块作用 b_j，未标记块只有单元素时非零，前缀各因素作用线性 parity 算子 τ，后缀各因素保持恒等。insertOps_marked/unmarked_long_zero/unmarked_singleton/insertion_unmarked_long_vanishes 逐项给出这个公式和所有无效分块真零；因此在齐次分次输入上取实际 parity τ(w)=(-1)^|w|w 就恰为原文 Koszul 插入号。证明本身推广到任意线性 τ，不要求另外建抽象分次结构公理。B_word 为真张量词上的插入式；B_low 由每个标记块大小不超过输入长度推出较短词上整份 B 为零；nonsingle_block_lt 证明任一非单块组合的每块严格短于整个词；single_word、B_top 证明刚好元数r时真正只余全词块，输出为真长度一的 b_r；project_B_word 对任意正长度真正取回 b_n。B_F_low/B_F_top 在实际有限分块上逐项证明，非全一项全部进入 B 的低次零分量，无需对高阶坐标值加假设。first_inverse_left/right 由真实全张量直和上 F、G 两侧互逆以及长度一公式推出线性项真互逆，firstEquiv 构造真正线性等价。conjugacy 从原题真实态射恒等式 FB=B′F 和 G 的真正逆恒等式推出 B′=FBG。conjugate_low/top 逐项经真实投影求得各较低 b′_m=0，及任意 r 输入的 b′_r=F₁ b_r(G₁⊗…⊗G₁)。leading_invariance 对真实多线性映射证明完整 vanishing/transport/nonvanishing；leading_transport 用真正 PiTensorProduct.lift 与 PiTensorProduct.map 明确写为 F₁ b_r (F₁⁻¹)^⊗r 的实际张量线性映射等式。原题假设为真实 A∞ 同构，本证明取其实际 F/G 分块表达、双侧逆和态射恒等式，所证命题更强，无需平方零、低阶变换额外零条件或额外特征限制。不主张另外证明一般 A∞ 余代数扩张定理或一般 Hochschild 类结论；不把原题结论假设为三角性，而是从真实分块构造和标记块运算推导。

## Verification

55 named Lean declarations compiled with actual Lean 4.29.1 and pinned Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, shared edits, commit or push.
