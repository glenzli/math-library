# 《点集拓扑》局部紧空间在紧化中是开子空间

固定教材对象：第173章命题173.1（第9–11行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `27439950047601ac26683359554f4d94df8f0ab8c0ef0c6495d4ae9eb6592509`。
含紧化设定和完整证明第7–11行 SHA-256
`d2eb969e61495762ec26f0059bc6797fb51b1c70fd0a15b1ddcbd5406a240633`，
本命题第9–11行 SHA-256
`02ac68d48501e0991beae4ceb43246faed8a0f5704bacabe50a0f80eb085dcc5`。

[Lean 模块](../LocallyCompactDenseOpen.lean) 对应
[稳定锚 h-44dd3d270cab47c8](../../../source-anchors/book-point-set-topology/17301-compactification-open-remainder.md)。
为避免不同书同号，新增锚使用独立 `book-point-set-topology` 正式编号 17301，
这是唯一锚页序号，不是原教材章节号；原教材仍为173.1。
实际新路径无占用、精准 claim，官方隔离扫描 `bookKey=book-point-set-topology`，
`chapter=17301`、`issueCount=0`，无需改共享配置。本模块只依赖固定 Mathlib。

## 数学内容

查 pinned Mathlib 和本库，未见此局部紧稠密嵌入在 Hausdorff 目标中为开嵌入、
非紧紧化余部非空紧闭直接定理。
已有局部紧紧邻域、诱导拓扑开集反像表示、Hausdorff 空间紧集闭、
稠密集与非空开集相交、嵌入反映紧性等结果，全部直接复用。

第一条公开定理 `locallyCompact_dense_isOpenEmbedding`：
固定原局部紧 X 中真实点 x，取紧集 C 包含 x 为其内点。
实际稠密嵌入 e 的诱导拓扑给目标开集 O，使其原像恰为 C 的内部。
e(C) 是实际连续紧像，因此在 Hausdorff 目标闭。
若 O 不包含于 e(C)，则 O 与 e(C) 的开补集的交是实际非空开集。
由真实稠密性，选与 e 的实际值域相交的点 e(y)；于是 y∈interior C 也属于 C，
又 e(y)∉e(C)，矛盾。所以 O⊆e(C)⊆range e。
每个 e(x) 都有 O 这样的实际开邻域，从而 e 的像确实开，真 IsOpenEmbedding。
这一结论甚至不需目标空间紧。

第二条公开定理 `compactification_remainder`：
若目标 K 还紧，则真实开像的实际补集闭而紧。
若补集为空，range e=univ，由真实嵌入反映紧集原像的等价式
可将整个紧 K 反映到原空间的全体，得到 CompactSpace X，
与原假设 ¬CompactSpace X 矛盾，故余部非空。
这完整实现命题两项结论，不额外要求原空间 Hausdorff，准确涵盖原文
（嵌入到 Hausdorff 目标本身给出源 Hausdorff）。
外部3例分别验证原文非紧紧化全部结论、OnePoint 的标准开嵌入，以及一般 Hausdorff 目标的开嵌入。
只计命题173.1一个编号对象、两条公开锚定声明；未声称后续173.2/173.3完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.LocallyCompactDenseOpen` 通过（897 jobs），
外部3例实际编译；两条新声明的传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理、占位证明。
共享 `verify_sources.py` 校验固定原文整文件、片段双哈希和实际锚、
真实 Lean 声明与公理；额外逐字对比独审稿。
Math Workspace 独立投影 prepare、lean verify/capture/build/coverage/dependencies 均通过；
1正式书域锚、2公开锚定声明，零未知、零漂移、真实内核构建通过。
未修改原教材、旧批路径或共享入口/配置。
