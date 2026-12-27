# 《点集拓扑》伪紧性与 Hewitt 实紧化紧性

固定教材对象：第190章命题190.3（第67–73行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `b680d0bdbf1ac87f24add9d2276bbfbbbd12a5c0d478e7f51169eeed416bf3e0`。
独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256
`785bd0f61c583b001528ee2790f237b6480488f50c724fd932c31bedbe17e8a0`；唯一差异是第7行后续闭子空间性质明示非空，与本命题无关。
含前置求值闭包及本命题完整证明的第9–73行逐字一致，
SHA-256 `febbbb9fab9561532f5106953a083e895d90b7cfa7b815bb26d81b050b8af43d`；
命题本身第67–73行片段 SHA-256 `f24ae6d09e4de54670bf41d9d8d3ad6699a5a5090a2cfc7454005be02c3864a6`。
固定 Git 整文件差异和严格审核中本数学对象完全一致分别记录。

[Lean 模块](../PseudocompactHewitt.lean) 对应
[稳定锚 h-23dc076ebeb66c00](../../../source-anchors/topology-pseudocompact-hewitt/01-pseudocompact-hewitt.md)。
只读依赖 [HewittRealcompactification.lean](../HewittRealcompactification.lean)（SHA-256
`fba184c5fe8195b194a27a9848162d341e31a1d2dd4fc46e582c5413eef1187d`）、
[PseudocompactGDelta.lean](../PseudocompactGDelta.lean)（SHA-256
`28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`），
后者传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)（SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
三者均逐字复制已验收前批模块作隔离编译。

## 数学内容

复用真实 Hewitt 构造：全体连续实值函数求值像在实数积中的实际闭包，
而伪紧性就是所有原空间连续实函数的绝对值有全局上界。
查 pinned Mathlib 与本库，已有 Tychonoff 定理、紧区间、紧集在 Hausdorff 中闭、
闭子集紧、闭包极小性、连续紧值域有界等，全部直接复用；
未见此真实 Hewitt 实紧化紧性与原空间伪紧性等价。

正向对所有真实连续实坐标选取绝对值上界 M_f，构造真实闭区间积
K = ∏[-M_f,M_f]。由 Mathlib Tychonoff 定理 K 紧，又在真实 Hausdorff 积中闭。
逐坐标绝对值不等式证所有真实原求值点包含于 K，故求值像的实际闭包包含于 K。
该闭包又为闭集，由紧集的闭子集紧，得到实际 Hewitt 子类型的 CompactSpace。

逆向若实际 Hewitt 紧，对任意原空间真实连续实函数 f，取其作为真实求值坐标 F，
定义 Hewitt 上 F 的连续投影，取其绝对值。
此连续实函数真实值域紧从而有上界；限制到各原空间标准求值点正是 |f(x)|，
因而原空间真实伪紧。这确立原命题的整双向结论，并不要求非空和 T35，
所以实际包含原文非空完全正则 Hausdorff 的假设。
外部导入3例实际核验：原文非空 T35 双向、任意紧空间的 Hewitt 紧、
实直线的 Hewitt 不紧。本次只计命题190.3一个对象、一条公开锚定声明；
未计入旧定理，未声称推论190.4完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离真实 `lake build MathLibrary.Topology.PseudocompactHewitt` 通过（1738 jobs），
外部3例通过；唯一新声明的传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理、占位证明。
共享 `verify_sources.py` 校验真实固定原文整文件及片段双哈希、实际锚、
实际 Lean 声明与公理；额外逐字对比独审稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
新旧合计4锚6公开锚定声明，零未知、零漂移，真实内核构建通过。
本次仅一新锚、一新公开定理，不修改旧模块、共享入口、原教材。
