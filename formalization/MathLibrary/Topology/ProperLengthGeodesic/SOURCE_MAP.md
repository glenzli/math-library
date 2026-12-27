# 《点集拓扑》真长度空间的实际测地线存在性

固定教材对象：第180章定理180.2（第45–65行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`），
固定 Git、独审和当前整文件逐字一致。
整文件 SHA-256 `b1bf578f77063a9277aa243690c8f63185de2828a1ea2798ca553f0e834f3d72`；
真实长度空间/测地线定义7–23行 SHA-256
`b3e8755461d5714bf35703ae9890ef92d199b89c79cf6dc5be9d6023cfaa2893`；
定理45–65行 SHA-256 `845977ee815e4a2309e1147b9954c1ed8cc907757e9433e4a17692f139ba97d0`。

[真实 Lean 模块](../ProperLengthGeodesic.lean) 对应
[稳定锚 h-1544d326ca80a88f](../../../source-anchors/book-point-set-topology/18002-proper-length-geodesic.md)。
实际独立书域页 book-point-set-topology/18002。
真实依赖此前已释放的 [CurveArclength](../CurveArclength.lean)（SHA-256
`b5736ac99c3c9157d07338fc3936d6967a9f54fc85fc1f1fd1916596b1df3c6f`）
和 [LengthSpaceMidpoints](../LengthSpaceMidpoints.lean)（SHA-256
`54827111b5d9dac6eef1bd0881fcd0c7e9486cd0a24a15a5cf75fa302918d729`），
前者给真实弧长因子，后者给源定义的实际长度空间量词及内在距等价。

## 数学语义与实现

任意真实 MetricSpace X、ProperSpace X；不要求实际工程或微分结构。
数学结论为任点对 x,y 的实际闭区间 subtype Icc 0 (dist x y) 到 X 的函数，
精确匹配两端点，且任子类型参数 p,q，实际距离等于实参数的距离。
Mathlib 已有 Arzelà–Ascoli、等度连续、紧性子列、距离连续等基础事实；
未发现原长度空间定义到实际等距参数闭区间的完整命名定理。

- 私有 normalized_curve：复用此前真实弧长参数化，构造实际在紧单位区间
  subtype 上的 BoundedContinuousFunction，端点保持、任两点成对距离的
  Lipschitz 系数为 D+ε，真实定义域为单位闭区间。
- 公共 normalized_geodesic：误差 1/(n+1) 产生候选连续曲线，统一 Lipschitz
  系数 D+1 且所有像在实际同一紧闭球。Mathlib arzela_ascoli 给真实候选
  函数族闭包紧，IsCompact.tendsto_subseq 取实际严格增指标的收敛子列，
  收敛在一致度量；评价连续保证各点收敛，端点保持，且统一上界系数趋 D。
  对任实际参数点对取距离极限得上界，再用两端点的真实三角不等式得下界，
  因而实际归一化距离等式成立。
- 公共 exists_geodesic：当 D>0，实际参数 t/D 属于真实单位区间，复合归一化
  函数给源闭区间上精确端点及距离等式；D=0 时，两端点相等，常值函数
  在真实单点参数域满足要求。距离等式是真 Isometry，故连续。
  私有 u0/u1 为真实单位区间的端点定义。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1923 jobs 成功，最终无警告。
3个外部例实际编译，验证由原内在距定义得到真实 Isometry、实际连续性及零长度，
2公开锚定声明、1私有支持证明与2私有端点定义均真实公理打印，仅依赖标准
propext、Classical.choice、Quot.sound。source verifier 实际重放1个 proved记录、
2公开声明公理、固定原文及片段哈希和正式稳定锚。

实际书域18002 issueCount=0；真实隔离投影含两个既往依赖及其稳定锚。
Math Workspace prepare、lean verify/capture/build/coverage/dependencies：
3 matched/current/BuildPassed、6锚定声明、0 unknown、0错误。
唯一警告是已存在18001的跨章编号间距chapter-gap，不涉及本新18002页面。
本次新增1完整proved来源对象、2公开锚定及3私有支撑；两既往依赖及源锚不改，
未修改任何旧批、共享入口、教材或配置。
