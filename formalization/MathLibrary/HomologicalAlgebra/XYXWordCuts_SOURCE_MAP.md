# The actual four cuts and three marks of xyx

- Exact source: [books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md:69–73](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md#L69-L73), SHA256 `510a7a08cf63d09d1d636b4d1be3547f140a3ae1a4efd196d36482192e20e9df`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:906–910](../../../books/homological-algebra/SOLUTIONS.md#L906-L910), SHA256 `2fdebd8cb03366e7401dee40090a342951470d8caf01075e9c67a852fbb14313`.
- Fixed Git revision: `e1c2244d74f7467f4af8a4c0c5772449d5780c98`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 5–24: `dbf397c6ca1fcdef38ae609e23dd0664b2f699ba0c861156bf1d5791956d98d5`.
- Published direct/transitive dependencies exact SHA: HochschildMarkedLetterExample `3ab84bf05d89e982494e56374209d64e4babecbd191824db6e62819f50c9fa1b`, TensorAlgebraHochschildOne `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`, TensorAlgebraHochschildZero `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`, FreeAlgebraWordCutResolution `d6d51f005c124be2cd456c294985a2580df925f0cfe349e905cafd7703cd727b`.

## Mathematical scope

原题69–73、配对解答906–910及词切口定义、边界和乘法语境5–24在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。A 是真实 FreeAlgebra k Bool，V 是实际两字母自由 k-模，Cut 为真实 A⊗A，Mark 为真实 A⊗(V⊗A)，B、BC、BM 是已证真正词基及张量积基。c0、c1、c2、c3 分别以实际张量基定义，cut_values 确认它们是原文的 1⊗xyx、x⊗yx、xy⊗x、xyx⊗1。m1、m2、m3 是三个位置的真正张量基标记，marked_values 展开它们为对应纯张量。boundary 等于此前已证实际张量复形边界（非自行拟定的相邻差映射），boundary_m1、boundary_m2、boundary_m3 分别直接应用其纯张量公式验证三个实际相邻差 c1−c0、c2−c1、c3−c2；boundary_sum 作真实张量加法抵消给 c3−c0。coefficients_unique 对任意域和任意三系数，按教材顺序分别对真实张量基末切口 c3、中切口 c2、切口 c1 读取坐标，依次推出 c=b=a=1；coefficients_iff 给准确充要条件。augmentation_values 使用实际乘法箭头 mu，直接在真实词基乘法上核验四切口送到同一 xyx。完整原题和配对解答；只是这一个具体词切口计算，不重复一般两项自由双模分解或将一般 Hochschild–Tor 比较计为已证明。

## Verification

28 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
