# 《点集拓扑》有限余部紧化的分区等价判据

固定教材对象：第175章命题175.3（第55–59行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、独立严格第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `f24173cf329fbb2c7ab62f3814e3b1de37e4dbe083766af62a7491952ec1bc34`；
原差异定义及完整命题第53–59行 SHA-256 `b00b0be3acac3210d193b70447d05d535518ed66b594c4634fb15fa84975c9bc`；
命题第55–59行 SHA-256 `5b0561b03ec15c6c43eae03b9bf9ea911e36e7cd06a53900d7f4680d85b2b9e6`。

[Lean 模块](../FiniteRemainderEquivalence.lean) 对应
[稳定锚 h-5b6c1cac3ca61ddb](../../../source-anchors/book-point-set-topology/17503-finite-remainder-equivalence.md)。
独立书域页 `book-point-set-topology/17503` 与17502相邻。
直接复用 [175.1具体分区紧化](../FiniteRemainderSectors.lean) SHA-256
`330a001ac9573ad2f9b380bce1339649c5bde063f1ae723890b7d4b68522fa0a`，逐字是已释放版本。
前批175.2仅为整章隔离投影另行验证，不是本模块直接依赖。

## 数学内容

固定 Mathlib 和本库未见此具体有限余部紧化等价判据；Mathlib 真实 Set.symmDiff、
紧集并紧性、Equiv.sumCongr、紧到 Hausdorff 连续双射成同胚、Nat.card_congr 等直接复用。
真实 `CompactMatching U V p` 为标签实际双射 p 下逐区实际对称差包含于某原紧集。

- `matching_homeomorph` 用真实不交和双射 Equiv.sumCongr，原点恒等、新点按 p。
  任目标开集含目标新增点时选取基本邻域紧集 K，再用见证紧集 L 包含实际区对称差；
  原区去 K∪L 后落入目标区去 K 后，所以对应原基邻域落入目标开集。
  原空间限制为恒等，按175.1定义的实际开集条件证连续；源真紧、目标真 Hausdorff，
  现有连续双射成同胚给实际保持原点和逐标签匹配的 Homeomorph。
- `homeomorph_matching`：给定任意实际保持原点的 Homeomorph H，
  新点不能送至原点（否则与某原点在 H 下同像）；对目标新点的实际逆像同理排除原点。
  从而真实逐标签函数单射满射，实际 Equiv.ofBijective 得标签双射 p，
  H 对指定每个新增点的作用恰为 p。目标的空紧集基本邻域开放，其逆像为原点
  邻域基对应的真新点邻域，包含源去某紧集的基本邻域。因此原区中不在目标区的部分
  包含在一个原紧集中；对真实逆同胚同理，合并二紧集给实际对称差包含于紧集。
- `sector_equivalent_iff`：两方向合并，精确给出所需 iff。
- `sector_equivalent_same_card`：真实标签等价及基数不变性给有限标签数相同。
  对 I=Fin r、J=Fin s，外部实际实例严格得 r=s；双射表达原文的置换条件。

4公开锚定定理，1支持定义与2私有支持证明，总计7显式命名新声明。
只计命题175.3一个编号对象；本书第175章3个编号对象的数学形式化均成立。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FiniteRemainderEquivalence` 通过（1049 jobs），
整章临时联合目标含既有175.1/175.2及本模块（1051 jobs）实际通过。
四外部例真实编译：完整 iff、指定匹配的真实同胚、任同胚诱导匹配及 Fin r/s 等式。
7显式命名声明公理核验均仅标准三公理。
共享 verify_sources.py 校验固定原文整文件及片段、实际稳定锚和4公开声明的公理；
额外逐字比对独审稿。Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过。
整章临时联合投影17501–17503相邻，prepare零错误警告，3锚12声明BuildPassed零未知/漂移；
新17503书域正式页 bookKey=book-point-set-topology、chapter=17503、issueCount=0。
自动依赖比较 unavailable，不作依赖映射完整性声明。
未改原教材、前批、共享入口或配置。
