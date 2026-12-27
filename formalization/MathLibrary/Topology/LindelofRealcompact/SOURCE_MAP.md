# 《点集拓扑》Lindelöf 完全正则 Hausdorff 空间实紧

固定教材对象：第190章定理190.2（第38–61行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `b680d0bdbf1ac87f24add9d2276bbfbbbd12a5c0d478e7f51169eeed416bf3e0`。
独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256
`785bd0f61c583b001528ee2790f237b6480488f50c724fd932c31bedbe17e8a0`；唯一差异是第7行后续闭子空间性质明示非空。
原实紧定义及性质的前两句逐字一致，SHA-256 `4d2f18b3c20ae9c0692a1acbfd8d58a5a468eb0785d43de6c1c56d7fba968e02`；
含前置求值闭包与定理190.1和本定理完整证明的第9–61行逐字一致，
SHA-256 `4f9044a0f5539cad27011c331abea9bebb00aeb20650dae9f680e809b0047bba`；本定理片段 SHA-256 `a39d4c0a79ec6ccb0f17bec5d3424d28b17efef63c7faa84ab45d9164fd99600`。
固定版本整文件差异与严格审核中的本数学对象完全一致分别记录。

[Lean 模块](../LindelofRealcompact.lean) 对应
[稳定锚 h-01b0fe32fb59f6b5](../../../source-anchors/topology-lindelof-realcompact/01-lindelof-realcompact.md)。
唯一只读依赖前批 `math1228-topo-hewitt-realcompactification-validated` 的
[HewittRealcompactification.lean](../HewittRealcompactification.lean)，模块 SHA-256
`fba184c5fe8195b194a27a9848162d341e31a1d2dd4fc46e582c5413eef1187d`，本次逐字复制作依赖，未修改。

## 数学内容

复用真实 Hewitt 构造，即在全部实值连续函数的积中实际求值像的闭包，
标准稠密嵌入、实际闭嵌入积都由前批已经证明。
查验 pinned Mathlib 及本库，已有任意开覆盖的 Lindelöf 可数子覆盖、几何级数可和、
一致控制函数级数连续性、连续非零函数倒数以及稠密映射等化等，直接利用；
未发现由 Lindelöf 完全正则空间实紧所得的此闭嵌入及无新增点结论。

第一公开定理 `hewittUnit_surjective_of_lindelof` 证明实际 Hewitt 中没有新增点：
假设 z 不是任何原空间求值点，则对于每个 x，必须有某个真实连续实函数坐标 f
使 f(x) 与 z 的对应坐标不同。所有坐标不等值开集因此覆盖 X；
选择实际可数子覆盖（有限情形允许重复），获得真实连续函数序列 f_n。
在整个实际 Hewitt 上定义教材的真实非负级数
T(w) = ∑ (1/2)^(n+1) * min(1,abs(w.val(f_n)-z.val(f_n)))，
即原文从1开始的几何权重。每一项连续且0≤该项≤该权重；
由实际几何级数可和与 Mathlib 一致上界控制证明 T 连续。
在 z 处所有项为0，因此 T(z)=0。
在每个原空间的标准求值像处，利用实际子覆盖，至少有一项严格正；
所有项非负故该项不超过实际级数，从而 T 在原空间像上严格正。
取真实原空间连续函数 x↦1/T(hewittUnit x)，作为真实 C(X,ℝ) 中坐标 r。
该坐标投影 R 在整个 Hewitt 连续。实际乘积 T·R 在稠密原空间像上等于1，
由已有稠密等化引理，整个 Hewitt 上都恰等于1。代入 z 得 0=1 矛盾。
这精确实现教材新增点反证，未假定 Hewitt 本身可度量或第二可数。

第二公开定理 `lindelof_realcompact` 利用上述满射证明原求值映射的实际像
等于真实闭包，因此为闭集；结合前批稠密嵌入和 Hewitt 到实数积的闭嵌入，
证明原 X 的实际求值映射是闭嵌入，提供教材定义的实紧性见证。
外部导入例在原文非空 T35 假设下返回实际同一宇宙的索引类型及闭嵌入见证，
以及 ℝ、ℕ 的 Hewitt 标准映射实际满射。
本次只计定理190.2一个编号对象，两条公开锚定定理。
证明未要求非空（因此包含原文非空条件），但未声称改变原教材实紧定义、
完成190.3或190.4，亦未重复计入前批定理。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.LindelofRealcompact` 通过（1736 jobs），
真实外部3例编译通过。两条新声明公理仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无新增公理和占位证明。
共享 `verify_sources.py` 校验固定原文一个对象整文件/片段双哈希、实际锚、
两条公开声明的真实签名与传递公理；额外逐字对比实际独审版本。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 通过；
本次与前批只读依赖合计2锚5公开锚定声明，零未知、零漂移、实际内核构建通过。
本次仅增加一个新锚两条公开锚定定理；隔离复制旧锚只改文件名。
未改原教材、前批模块或共享入口。
