# 《点集拓扑》连续紧子水平函数与相容真度量

固定教材对象：第177章定理177.2（第28–41行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独立审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `2be5e79267db3bd290451b651be57d9b80317d49a227b1b851a013451fe950fd`；
含原真度量定义、必要性及完整本定理第7–41行 SHA-256 `33837d69a02daa759ceedb710377f85705cc67bb317185309592a4e1132eb6ae`；
定理第28–41行 SHA-256 `1ba99e217ad35947b11e9cb301183c9c84dc58235dc31e0801505f99377f98e3`。

[Lean 模块](../CompatibleProperMetric.lean) 对应
[稳定锚 h-d4a48fa12be03a80](../../../source-anchors/book-point-set-topology/17702-compatible-proper-metric.md)。
独立书域页 `book-point-set-topology/17702`，按正式章号回填；
未改旧页及共享配置。

## 数学内容

Mathlib 已有真度量的局部紧、第二可数和 sigma 紧标准必要性实例、
实际 CompactExhaustion.choice、Urysohn 引理、MetricSpace.ofDistTopology 及
MetrizableSpace 选择原相容 metric 等，直接复用这些标准工具，不重复证明177.1。
未见固定 Mathlib 或本库已有此原式新度量结构、精确同拓扑与真性组合定理。

1. `exists_compact_sublevels`：真实紧穷竭 K_n，正规分离 K_n 和
   int K_(n+1) 的补，选择连续实 f_n 在前者为0、后者为1、值域[0,1]。
   以实际逐点有限支 finsum 定义 F。在 K_m 上等于首m项有限和；
   任一点有 int K_(m+1) 邻域，统一以首m+1项有限和表示，由 ContinuousAt.congr
   得连续；非负由有限和非负。给定实 b，选整数 N>b，
   若 x 不在 K_N 则前N项全为1；取包含 x 且编号≥N的 K_m，真实有限和比较
   得 F(x)≥N>b。实际子水平集闭且落在紧 K_N，故紧。
2. `augmentedDistance` 精确原公式 min(1,d_0(x,y))+|F(x)-F(y)|。
   截断原距离的三角不等式、绝对值差三角不等式、非负以及零值强制原距零。
   正且小于1的合适新球控制原距；反向，由F在原度量连续性取小原球，
   使原距及函数值差各小于一半指定新半径。因此实际两拓扑相同。
   用真实 MetricSpace.ofDistTopology 给实际度量结构。
   `augmentedMetric_spec` 给原拓扑字段定义相等与实际距离字段公式，
   原 MetricSpace 参数真实保留。
3. `augmentedMetric_proper`：由同拓扑和真实闭球闭性，新metric闭球为原闭集；
   距离公式及截断原距非负给球内 F(y)≤F(x)+r，故球是紧子水平集闭子集。
   对所有真实闭球得实际 ProperSpace。
4. `exists_compatible_proper_metric_iff`：原 t 可度量，左侧存在实际 m:MetricSpace X，
   其诱导拓扑字段精确=t 且 m 真 ProperSpace；右侧原t局部紧与sigma紧。
   必要方向直接复用Mathlib标准实例并沿原拓扑相等传递；
   充分方向真实构造 F，选原相容旧metric，再用实际新公式。

4公开锚定及3支持（2定义、1私有证明）共7显式命名新声明。
只计定理177.2一个编号对象；177.1的标准必要性不另计，不声称177.3/177.4完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompatibleProperMetric` 通过（1755 jobs），
四外部例通过：任意原可度量t有实际相容真MetricSpace、连续非负紧子水平函数、
精确原距离公式同拓扑真性、实际真度量的必要方向。
7命名声明公理均实际标准三公理。共享 verify_sources.py 核验固定源整文件、
片段、稳定锚及4公开声明真实公理；额外逐字比对固定与独审稿。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过。
新正式页 bookKey=book-point-set-topology、chapter=17702、issueCount=0，
一锚4声明 BuildPassed、零未知/漂移，独立prepare零错误/警告。
临时将前17503和后17801加入同书域投影，实际出现分组编号跨章间距的
chapter-gap两警告（17702及17801，零错误），未改旧锚编号或共享配置。
自动依赖比较 unavailable，不作依赖映射验证完成声明。
未改原教材、旧批、共享入口或配置。
