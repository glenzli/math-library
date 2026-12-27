# 《点集拓扑》实紧伪紧空间的紧性

固定教材对象：第190章推论190.4（第75–77行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `b680d0bdbf1ac87f24add9d2276bbfbbbd12a5c0d478e7f51169eeed416bf3e0`。
独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256
`785bd0f61c583b001528ee2790f237b6480488f50c724fd932c31bedbe17e8a0`；唯一差异是第7行后续闭子空间性质明示非空。
实际实紧定义和完全正则性前两句逐字一致，SHA-256 `4d2f18b3c20ae9c0692a1acbfd8d58a5a468eb0785d43de6c1c56d7fba968e02`。
相关求值闭包、定理190.1、190.2、命题190.3和本推论第9–77行逐字一致，
SHA-256 `b95821795bdfcc8400960527636398ac81ade5c87b2c33becb962718cae8caf3`；
本推论第75–77行 SHA-256 `08c5141fd8842ed73767d5bac80d12561395ba088d48f8db6abbefa5af6a2030`。
固定 Git 整文件差异和严格审核中本数学对象完全一致分别记录。

[Lean 模块](../RealcompactPseudocompact.lean) 对应
[稳定锚 h-8df4e7697b6566fb](../../../source-anchors/topology-realcompact-pseudocompact/01-realcompact-pseudocompact.md)。
只读依赖五个已验收模块，逐字复制隔离核验：

- [HewittRealcompactification.lean](../HewittRealcompactification.lean)，SHA-256 `fba184c5fe8195b194a27a9848162d341e31a1d2dd4fc46e582c5413eef1187d`
- [LindelofRealcompact.lean](../LindelofRealcompact.lean)，SHA-256 `b717552fd0eb1f9ebaf5c73f545d7ecb4985630a9eabceb8c16b1d5d0a374a3e`
- [PseudocompactHewitt.lean](../PseudocompactHewitt.lean)，SHA-256 `047d50759ba115f82e406095c111dc29690774beee119ac624913b0219fb972b`
- [PseudocompactGDelta.lean](../PseudocompactGDelta.lean)，SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`
- 后者传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)，SHA-256 `18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`。

## 数学内容

复用真实 Hewitt 实紧化、实际真实伪紧定义和已证明的命题190.3（伪紧当且仅当 Hewitt 紧）。
查 pinned Mathlib 与本库，已有闭嵌入给出 T35、连续稠密等化、
同胚迁移紧性、连续紧实值域有界等，直接复用；未见本实紧伪紧性与紧性等价结论。

第一条定理 `realcompact_pseudocompact_iff_compact`：
原实紧性以任意真实实数积的闭嵌入见证表达，允许不同宇宙的索引类型。
真实闭嵌入自身诱导 T35，不需要额外假设完全正则性。
给伪紧性，调用已证明命题190.3 得实际 Hewitt 紧；
按已证明定理190.1 将 X 的恒等映射延拓为连续 q，从真实 Hewitt 到 X。
延拓定义直接给 q(e_X(x))=x；反向复合 e_X∘q 在全部真实稠密求值像上等于恒等映射，
由两个连续映射在稠密集相等的定理，延拓到整个 Hewitt。
利用两个互逆的连续函数构成实际 Homeomorph，将真实 CompactSpace 迁移至 X。
反向对任意连续实值函数，绝对值连续且紧值域有上界，得到原 Pseudocompact 定义。
这完整等价允许空空间，因而涵盖原文非空条件。

第二条 `compact_of_lindelof_pseudocompact`：
复用已证明定理190.2的实际全实值函数求值闭嵌入见证，
应用第一条的正向得到 Lindelöf 完全正则 Hausdorff 伪紧空间紧，
精确实现原推论附带的特别结论。
外部3例依次验证真正任意实数积闭子集、非空 Lindelöf 原假设及整实数积。
本次只计推论190.4一个编号对象、两条公开锚定声明，
不计前批已验收的定理和命题，亦不宣称第79行未编号 Stone–Čech 后续讨论已形式化。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离真实 `lake build MathLibrary.Topology.RealcompactPseudocompact` 通过（1740 jobs），
外部3例通过；两条新声明的传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理、占位证明。
共享 `verify_sources.py` 校验固定原文整文件和片段双哈希、实际锚、
实际 Lean 声明和传递公理；额外逐字对比独审稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
六锚十条公开锚定声明（含前批依赖），零未知、零漂移，真实内核构建通过。
仅一新锚、两条新公开定理，未修改旧模块、教材或共享入口。
