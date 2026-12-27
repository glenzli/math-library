# 《点集拓扑》正则闭子空间保持伪紧性

固定教材对象：第191章定理191.2（第19–25行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源逐字一致，
整文件 SHA-256 `f0358d505c33c13754bf68efff7971690f0912823ddb208422c391ae68275733`。
含正则闭定义与完整证明的第17–25行 SHA-256
`eeb1a5b770c83ff89861bd0ba7ef26a4085e174dda497927bf991b32d7867a77`，
本编号定理第19–25行 SHA-256
`c2d210c4bcf0c31ebc220f35484e129a3bbb3b73252a962a4d161b46a2eb9474`。

[Lean 模块](../PseudocompactRegularClosed.lean) 对应
[稳定锚 h-b59d341d63fb7824](../../../source-anchors/topology-pseudocompact-regular-closed/01-pseudocompact-regular-closed.md)。
只读复用 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean) 的真实伪紧定义
（SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`），
其传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)（SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
二者均逐字复制隔离核验。

## 数学内容

查 pinned Mathlib 和本库已有完全正则分离函数、子空间开集的诱导表示、局部有限支持和
的连续性等，直接复用；未见此正则闭子空间保持伪紧性直接结论。
本证明直接构造原教材局部有限族论证所需特例，避免调用之前模块的私有引理。
第一条定理 `pseudocompact_closure_of_isOpen`：
设真实开集 U 的实际闭包子类型上存在无界绝对值的连续实函数 f。
对每个自然数 n，R 中严格不等式 |f(x)| > n 的真实相对阈值集 V_n 非空且开。
由子空间诱导拓扑，取原空间开集 O_n，使 V_n 等于 O_n 在闭包中的相对迹。
由开集 U 的闭包定义，实际开集 W_n = O_n ∩ U 非空。
对于 X 中不在闭包的点，取开补集即不命中任何 W_n。
而对于在闭包内的点 x，f 绝对值小于 |f(x)|+1 的相对开邻域可提升为 X 中的开邻域。
若该邻域命中 W_n，令交点为闭包中的点 w，则 n < |f(w)| < |f(x)|+1，故索引 n 落在真实有限自然数初段。
这确实证明整个 W_n 族在 X 中局部有限，不依赖族的互不相交性。

每个 W_n 取一点 x_n。完全正则性给出连续 [0,1] 值函数 g_n 在 x_n 处为0、W_n 外为1。
定义 b_n=(n+1)(1-g_n)，各项非负且连续，实际支持包含 W_n。
因此 b_n 的真实支持族局部有限；Mathlib 的 continuous_finsum 给出连续非负函数 B = ∑ᶠ b_n。
在 x_n 处第 n 项恰为 n+1；所有项非负且点值的非零项有限，因此 B(x_n)≥n+1，
与原空间的真实伪紧性矛盾。故 U 的真实闭包子空间伪紧。

第二条定理 `pseudocompact_of_regularClosed` 使用教材等价定义
closure(interior F)=F，直接调用第一条而得真实子类型 F 的伪紧性。
两条声明不需要额外 Hausdorff 或非空假设，因完全正则性即足以完成所需分离；准确包含原文情况。
外部3例真实验证原文非空 T35、任意紧完全正则空间的开集闭包、空开集闭包。
只计定理191.2一个编号对象，两条公开锚定声明。不声称任意闭子集都保持伪紧。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.PseudocompactRegularClosed` 通过（1737 jobs），
外部3例实际编译；两条新声明传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理和占位证明。
共享 `verify_sources.py` 校验固定原文整文件、片段双哈希与实际锚、
实际 Lean 声明和公理；额外逐字对比独审稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
3锚4公开锚定声明（含旧批只读依赖），零未知、零漂移、真实内核构建通过。
本次只新增一锚两公开定理，不改原教材、共享入口、前批模块。
