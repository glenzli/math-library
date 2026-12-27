# 《点集拓扑》有限余部紧化的反向分区刻画

固定教材对象：第175章定理175.2（第41–47行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、独立严格第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `f24173cf329fbb2c7ab62f3814e3b1de37e4dbe083766af62a7491952ec1bc34`；
原外部分区定义、前一定理及本定理第7–47行 SHA-256 `c1048606d9943d256fd42406afd1b0931657f45bad15f3012d5cf9242f44d816`；
定理第41–47行 SHA-256 `b54b9ac8d2631069868db1353126f0f2a1851f53f443ad224d59e7cbed2df4fa`。

[Lean 模块](../FiniteRemainderConverse.lean) 对应
[稳定锚 h-1752407d3de947d8](../../../source-anchors/book-point-set-topology/17502-finite-remainder-converse.md)。
独立书域页 `book-point-set-topology/17502` 与17501相邻；未改旧页。
精确复用 [175.1真实分区拓扑构造](../FiniteRemainderSectors.lean)，
模块 SHA-256 `330a001ac9573ad2f9b380bce1339649c5bde063f1ae723890b7d4b68522fa0a`，逐字为已释放验证版。

## 数学内容

固定 Mathlib 和本库未见实际反向有限余部外部分区刻画。直接复用 Mathlib
有限点集 t2_separation、紧 Hausdorff 正规性、嵌入紧性反射、稠密集与
非空开集相交、Filter.HasBasis、紧到 Hausdorff 连续双射成同胚等。
输入是实际紧 Hausdorff Y、真实稠密嵌入 e、有限标签 xi 单射且
range xi = (range e)ᶜ。定义真实 `existingBasic e xi U i K` 为
单点 xi_i 与 e(U_i 去 K) 的并，并非任意抽象邻域模型。

- `exists_exterior_partition`：有限集分离定理选余部点互斥开邻域，
  正规性逐点缩成闭包落在各原开邻域内的 W_i，因此闭包两两不交。
  取 U_i 为 W_i 的 e 逆像，实际开性及不交。各 W_i 并补在紧 Y 内闭紧，
  完全落原密嵌像；嵌入反射其逆像紧性，得 U_i 并的紧补。
  若 U_i 包含在原紧集 K 中，则 W_i 去 e(K) 含 xi_i 非空开，
  实际稠密源像与之相交矛盾，故每区非相对紧。
  对每个紧 K，实际基本邻域等于 W_i 去 e(K)，因此开放；
  反向任含该新点开集 O，closure(W_i) 去 O 闭紧且完全落入原像，
  原空间逆像 K 紧且实际基本邻域含于 O。两方向正是给定紧化中的真实邻域基。
- `partition_recovers_homeomorph`：从175.1真实 SectorSpace U 用
  Sum.elim e xi 构造比较映射。原嵌入和标签真实单射、余部恰原像补给实双射。
  按175.1开集定义，原嵌入连续及目标真实基邻域性质给比较映射连续；
  源紧而目标 Hausdorff，得实际 Homeomorph，保持每个原点和每个单独新增点。
- `finite_remainder_classification`：得外部分区、原紧化真实邻域基和
  保持源及标签同胚同时成立的一组实际见证。

三个公开锚定定理，5支持（两定义其中一私有、三私有证明），总计8显式命名新声明。
只计定理175.2；不额外计恢复同胚为编号对象，不声称175.3完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FiniteRemainderConverse` 通过（1049 jobs），
三个外部例真实编译：给定紧化中精确邻域基、保持原点及余部编号的真实同胚、
Fin r 的完整真实反向刻画。
8显式命名新声明实际公理核验：existingBasic 与 comparisonMap 无公理，另6仅标准三公理。
共享 verify_sources.py 校验精确源哈希、稳定锚及3公开声明真实公理；额外逐字比对独审稿。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过。
新1锚3公开声明和依赖1锚5声明，共2锚8声明 BuildPassed，零未知/漂移；
17501/17502同书域相邻，独立投影 prepare 零错误/警告，新页 bookKey=book-point-set-topology、
chapter=17502、issueCount=0。自动依赖比较 unavailable，不作依赖映射完整性声明。
未改原教材、前批、共享入口或配置。
