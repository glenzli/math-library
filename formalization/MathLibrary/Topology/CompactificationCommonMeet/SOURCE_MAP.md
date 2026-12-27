# 《点集拓扑》紧化族的共同可延拓读数下确界

固定教材对象：第174章定理174.2（第62–66行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `db4420a42231382279bc17b7dbdbbc5f25fca77fee8733f482c2e10683967356`。
共同读数及求值闭包构造与整条证明第43–66行 SHA-256
`3b7edeb8d89c9b2e514145fc159e9b28545b6b0b5662fe7807c82b672a1d1243`，
本定理第62–66行 SHA-256 `909db4034fe99f7791bbe0e34a0ac62421a52ab62a49b8897a3026fa3adc50ff`。

[Lean 模块](../CompactificationCommonMeet.lean) 对应
[稳定锚 h-3282539e03fde0d7](../../../source-anchors/book-point-set-topology/17402-compactification-common-meet.md)。
独立书域页 `book-point-set-topology/17402`，与此前17401相邻。

## 数学内容

在固定 Mathlib 及本库未发现具体共同可延拓全读数闭包的紧化下确界定理。
直接复用 Mathlib OnePoint 开集刻画、完全正则分离、真实连续函数空间、
紧 Hausdorff 值域闭嵌入、闭包子类型稠密性、范围同胚、Tychonoff 与闭包极小性。
复用 [密嵌入开放性](../LocallyCompactDenseOpen.lean) 和
[真实依赖积闭包因子化、比较关系](../CompactificationDiagonalJoin.lean)；
依赖文件逐字匹配已释放的校验版。

- `Extendible j f`：真实连续单位区间读数 f 沿 j 真有连续延拓；
  `CommonReads j`：所有（不是选取的某个子族）共同可延拓读数子类型；
  `meetEval`、`MeetSpace`、`meetUnit` 分别是实际全读数求值映射、
  实际求值像闭包的子类型、标准原空间映射。
- `meet_compactification`：局部紧 Hausdorff X 的每个密嵌入 j_i 开放，
  塌缩映射将余部送至 OnePoint X 的无穷点而原像点送至原点。
  不含无穷点的开集的原像为原开集经开放嵌入的像；
  含无穷点时补集原像为原紧集的像，是闭集，故塌缩连续。
  一点紧化的完全正则分离给每个原开邻域中的点一个共同读数，
  在点为0、邻域外为1。用这些分离点，及小于1/2的开柱集恢复每个原邻域。
  标准映射在实际闭包中稠密，由乘积紧性与闭包含得实际紧 Hausdorff 紧化。
- `meet_lower_bound`：为每个共同读数选取在真实 K_i 上的连续延拓，
  由已有实际依赖积闭包因子化构造保持原点的比较映射 K_i→M。
- `meet_extendible_iff`：M 上延拓的任意读数与实际逐项比较复合便可在全部 K_i 延拓；
  反之取该共同读数的实际坐标投影得到 M 上延拓。准确是两集合的相等。
- `meet_isGlb`：首先 M 是逐项下界；给定任意另一共同下界紧化 k:X→L，
  L 上每个真实连续单位区间函数限制到 X 就是共同读数，
  在 M 取相应坐标得到 M→[0,1]^(C(L,[0,1])) 连续乘积映射。
  L 的全读数评价是连续单射（完全正则分离）且紧 Hausdorff 因而闭嵌入；
  乘积映射在 M 原稠密像上落入其闭像，故所有值落入。
  复合该闭嵌入值域同胚的逆得到 M→L 实际保持源比较映射，即最大下界性质。

保留原文局部紧 Hausdorff 假设；实际证明还允许原空间紧及空指标，
但只计本条具体编号定理，不额外将174.4整体完备格或其他未编号结果计成完成对象。
四公开锚定声明，五支持定义（含两个 abbrev）及四私有支持证明，共13个新声明。
四外部真实例分别验证实际紧化、逐项保持源比较、延拓双向等价和下界泛性质。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompactificationCommonMeet` 通过（1741 jobs），
四外部例通过；13新声明实际公理检查均仅 `propext`、`Classical.choice`、`Quot.sound`。
共享 verify_sources.py 验证固定原文整文件、片段双哈希、稳定锚和4条公开声明的实际公理；
额外逐字对比固定原文及独审稿。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均已通过构建；
新锚1个、4声明，原两个依赖锚合计另6声明，3锚皆 BuildPassed，零未知/漂移；
当前书域正式页 bookKey=book-point-set-topology、chapter=17402、issueCount=0。
隔离 prepare 的唯一 chapter-gap 警告归属前批17401（跨章数字分组间距），非本新页；
自动依赖比较3锚 unavailable，不作依赖映射完整性声明。
未修改原教材、旧锚、前批、共享入口或配置。
