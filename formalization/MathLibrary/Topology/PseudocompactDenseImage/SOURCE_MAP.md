# 《点集拓扑》伪紧性在连续满射、稠密扩张与有限并下保持

固定教材对象：第191章命题191.1及其紧接的有限并说明（第7–11行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源逐字一致，
整文件 SHA-256 `f0358d505c33c13754bf68efff7971690f0912823ddb208422c391ae68275733`。
编号命题及紧接有限并第7–11行 SHA-256
`a68f9a50a5b561fe605c7d0a98596da695a8c9c3e3afe3ee36b5c8175a7758a6`，
编号命题本身第7–9行 SHA-256
`cc4565d6fddf370c63abc534f27e85ef4a5390745bbc830eec289dd44974d534`。

[Lean 模块](../PseudocompactDenseImage.lean) 对应
[稳定锚 h-29f592ade1dac04f](../../../source-anchors/topology-pseudocompact-dense-image/01-pseudocompact-dense-image.md)。
只读复用 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean) 的真实伪紧定义
（SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`），
其传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)（SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
二者逐字复制隔离核验。

## 数学内容

查 pinned Mathlib 和本库已有连续函数复合、连续不等式闭集、实际闭包极小性、
稠密像闭包等于全空间、有限集合有实上界等，直接复用；未见本伪紧保持性质直接结论。
第一条 `pseudocompact_of_continuous_denseRange` 证明一般的连续稠密像：
每个目标连续实函数拉回源空间连续且有绝对值界 M。
包含源实际像的目标闭集 S = {y | |f(y)| ≤ M} 由连续不等式给出；
闭包极小性和稠密性证 S 包含目标全体，所以原目标伪紧。

第二条 `pseudocompact_of_continuous_surjective` 由真实满射的稠密像性质应用首条；
第三条 `pseudocompact_of_dense_subspace` 取实际子空间子类型的连续包含映射，
由 Dense S 得到其真实 DenseRange，应用首条。二者是原编号命题的两个精确组成部分；
首条反映二者共享的更一般论证。

第四条 `pseudocompact_of_finite_cover` 实现教材第11行紧接无编号有限并：
任意有限索引族的真实伪紧子空间若覆盖原空间，则每个连续实函数在各子空间的真实限制
存在上界；各上界形成有限值域，由有限实集合有上界取共同上界 B；
原空间每一点落入一个实际子空间，因而原函数全局有界。
不用任何分离公理、开或闭假设，允许空有限索引（覆盖条件此时强制原空间空）。
外部三例真实检查连续映射的实际值域伪紧、任意稠密子空间扩张、
两任意伪紧子空间并覆盖原空间。

本次只计命题191.1一个编号数学对象，四条公开锚定定理，
其紧接有限并不另计编号对象，亦未声称其后的两个反例已形式化。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离 `lake build MathLibrary.Topology.PseudocompactDenseImage` 通过（1719 jobs），
外部3例实际编译；四条新声明传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理和占位证明。
共享 `verify_sources.py` 校验固定原文整文件、片段双哈希、实际锚、真实声明与公理；
额外逐字对比独审稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
3锚6公开锚定声明（含旧批只读依赖），零未知、零漂移、实际内核构建全通过。
本次只新增一个锚、四条公开定理，不改原教材、共享入口、前批文件。
