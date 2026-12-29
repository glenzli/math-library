# Approximation theory — Ch.59 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Real homogeneous polynomial elevation and actual coefficients, finite coloured population sampling, no-collision conditional bound, compact simplex positive margin, quantitative Pólya certificate and sharp explicit examples. Frozen local dependencies reused; no shared-entry change.

- 5–32 theorem h-1a740dc98abd0c41: 实际齐次多元多项式、精确升阶普通系数与 Bernstein 系数、实际多项式恒等式和单纯形评价。 通过实际 MvPolynomial.coeff 与指数 Finsupp，普通系数由下降阶乘比与多项式系数精确连接；非指定次数系数为零、非齐次项齐次化保持单纯形取值。
- 34–57 theorem h-bf5ccf8040cd9fdb: 真实升阶 Bernstein 系数与齐次多项式网格值一致误差不超过 A r(r−1)/(2n)。 使用真实有限带色编号样本、颜色事件与互异事件基数，得到逐单项式概率误差，再用三角及有限加权求和，包含边界和 r=0/1。
- 59–76 theorem h-549e19b363d7491e: 严格正性给实际紧单纯形正最小值，明确次数阈值，普通幂全系数严格正；正系数证书反方向。 实际闭单纯形是紧坐标单纯形重心映像；真实连续 MvPolynomial 取最小值，明确 n>A r(r−1)/(2μ)，取自然数 n≥max(r,1)，普通系数乘多项式系数正；逆向基函数和为1。
- 78–90 theorem h-87b4cc0cce37a753: 实际 (x−y)^2 在单纯形非负并取零，任意 n≥2 总有负 Bernstein 系数；加 ε 后精确平移。 实际齐次多项式评价为平方及 ε 移位；选择 n/2 中心索引，由奇偶精确式或平方<分子阈值得负系数反例。非负系数确能推出非负函数。
- 94–98 exercise h-c514a0b1fe6f03db: 精确单项式升阶：普通幂系数唯一索引α−β，下降阶乘零情形。 实际多元多项式乘法、指数和、普通单项式系数求和，唯一γ=α−β；阶乘积比值直接证明，若某个β_i>α_i 则无重标且乘积为零。
- 100–104 exercise h-507fdc5105be72d0: 真实带色有限总体和有放回样本，H/D/H∩D 实际基数；每对碰撞概率1/n、并集界和 r=0/1 精确零误差。 Σ颜色×编号的实际有限人口和按颜色标签的指定 r 个抽取位置，实际有放回函数样本、互异即 Injective；按颜色限制和嵌入等价精确计算 H、D、交集，实际任意两位置重复概率，用较小位置与较大位置有序索引的并集得到碰撞界，条件化差由事件分割证明。
- 106–110 exercise h-ba92bf58c2eb3ca3: ε=1/4 时真实 A=4、μ=1/4、17充分；4次中心系数−1/12达最小，5次最小1/20>0。 原实际 homogeneous 系数精确展开及真最小值；采用 general Polya threshold，真实 Bernstein 升阶系数逐点检查并给出两最小值具体节点。
- 112–116 exercise h-2aa47838baf52cb4: 任意 n≥2 的中心负系数奇偶精确公式 −1/(n−1) 或 −1/n。 实际二变量二次计数集、下降阶乘、精确系数和节点成员，奇偶回代求精确负值。结合非负实际函数和非负系数证书逆向。
- 118–122 exercise h-b7e8a9261a17abfb: 三变量平方和 A=3、真实最小值1/3、10充分；二、三次零系数，四次全部严格正。 实际三变量齐次多项式、精确普通/升阶系数、三变量平方差证明 μ=1/3；给二、三次具体零索引及四次某坐标≥2 令下降阶乘和严格正。
