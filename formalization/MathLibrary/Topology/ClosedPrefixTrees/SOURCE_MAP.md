# 《点集拓扑》闭前缀树的分支空间

固定教材对象为第163章命题163.1（第19–32行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整页字节一致。
整文件 SHA-256 `e52c6c9725f21b700817e61cb3ef9933ac3c48395f578efbaf929ae2077800ef`；
定义及完整结论7–32行 SHA-256
`7a981b9dfffae082d44a8bce5e90ebdb6631c6982be8ef768bb3da4a37cb880a`；
原命题及闭包表示19–32行 SHA-256
`12708cd74556f9391e1fe18e78eb98afb1370606ce9bee563c24d7d6966fb9c4`。
[精确来源索引](SOURCE_INDEX.jsonl)，
[稳定锚 h-2d365bea1b6f0073](../../../source-anchors/book-point-set-topology/16301-closed-prefix-trees.md)。

## 完整数学语义

[Lean模块](../ClosedPrefixTrees.lean) 实际使用自然数离散空间的可数积，
并将标准库逆向列表 `PiNat.res` **明确反转**，定义为原文正常顺序有限前缀。
证明前缀长度、在末尾添加自然数、前缀相等与前n坐标相等的充要性，
以及短前缀为长前缀的真正 List 前缀关系。
`PrefixTree` 对普通前缀关系向下封闭，允许空树；非空时含空串。
`wordCylinder` 按照原定义由有限词刻画，精确等于标准柱集（当词由实际序列给出），
且对任意有限词开闭。分支空间 `branches` 定义为**每个有限前缀属于该树**
的全部无限序列。

* `isClosed_branches`：不在分支空间的点具有实际非法前缀；
  与它共享该前缀的整个开柱集都不在分支空间，因此补开。
* `treeOfSet`：节点严格为与任意集合 F 交非空的有限柱集所对应的词，
  用真实普通前缀关系证明向下封闭。
* `branches_treeOfSet`：实际等式 `branches (treeOfSet F) = closure F`。
  闭的分支空间包含 F，故含其闭包；反向若点不在闭包，
  复用 Mathlib 已有闭集外点存在分离柱集定理，与每个前缀必有实际 F 中见证矛盾。
* `closed_iff_branch_space`：闭集当且仅当存在真正前缀树，其全部分支恰为该集。

Mathlib 已有前缀柱集及闭集外点分离柱集等通用工具，直接复用。
未发现原完整前缀树表示定理的直接标准声明。
1完整编号对象；17公开手写声明（4主锚、13支持），不另计定义、未编号例子或后续紧性。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1678 jobs 实际构建通过，无源警告。
7个外部真实 Lean 例验证正常前缀次序、任意树闭性、任意闭包等式、
空集及单点边界、普通列表前缀关系和完整闭集表示。
17公开声明真实传递公理均在标准三公理集合内，6无公理、3仅propext、
4依赖propext/Quot.sound、4依赖标准三公理。
Math Workspace 新书域唯一页、精确源索引、Lean核、四实际锚及标准公理回放；
仅新增独立四本地工件，不提交推送，不改旧批、共享入口、受限范围或旧结构冲突。
