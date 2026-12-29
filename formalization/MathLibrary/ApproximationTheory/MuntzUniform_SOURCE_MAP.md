# Approximation theory — Ch.16 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Eleven source objects, five paired exercise answers; exact spans and declarations in JSONL.

- 7–13 definition h-d65e875817d360c5: 实际 Lebesgue L² 的积分算子 I、点态 √x 与两点 √|x−y| 界、连续性及一致范数界。 实际 Hilbert 指示函数、Lebesgue 限制测度、Bochner 区间积分相等；Cauchy–Schwarz、真实 ContinuousMap 和有界线性映射、积分幂的精确公式。
- 15–23 proposition h-10be39dd2e1651d0: 所有 q>1/2、有限互异 λ_j>1/2 的实际连续幂组合存在积分投影逼近，实现精确乘积一致上界。 实际 L² 移位指数投影，有限维真实 Hilbert starProjection 范数最小，上一章真实 Gram 距离乘积，线性积分把移位幂送入原张成空间；含 n=0 与 q 同指数。
- 25–25 example h-2e432fccb9b11293: 真实投影导数系数3/2、积分3x²/4、实际一致误差精确1/3且小于误差上界1/2。 实际 L² 内积系数、正交残差及积分，连续映射一致范数上界和 x=2/3 达到。
- 29–29 definition h-a04c9086275abf38: 真实 C₀[0,1] 是实际连续函数范数空间的闭子空间，零点求值为零；所有正幂组合包含其中。 实际 C(Icc 0 1,ℝ) 范数、Submodule、求值连续、真闭集。
- 31–38 theorem h-c912af5b1316af8b: 经典 Müntz–Szász 两个完整 iff：正严格增长并趋无穷的指数列在 C₀ 及加入常数的 C[0,1] 稠密分别等价于倒数级数发散。 真实 C(Icc 0 1,ℝ) 的闭包；从 L² 移位尾部经实际积分，所有 q>1/2 的幂在闭包；Weierstrass、减常数误差至多两倍；反方向经真实 C→L² 收缩线性映射与一般 L² 判据，任意表外正幂在级数收敛时有严格正一致误差。
- 40–40 remark h-4c28a26b7a114bb4: 常数项与正幂分离：所有正幂张成的闭包在零点为零，不能覆盖全部连续函数。 实际连续求值与闭子空间，判据明确保留指数趋于无穷假设；仅对应此段端点阻碍，不声称完整广义 Müntz 定理。
- 46–50 exercise h-32711c6ef6ebc020: 偶数幂及常数在[0,1]实际一致稠密，y=x²变量替换另一独立证明；[-1,1]所有偶数幂组合拟合 x 至少误差1。 实际倒数级数发散并满足指数判据，连续平方根组合与实际普通多项式逼近，端点等值证明与真实有限组合。
- 52–56 exercise h-524a37c3bc116713: 实际偶数指数投影积分上界精确为中心二项式系数/4ⁿ及阶乘比；√n 乘该上界趋1/√π，有实际 O(n⁻¹/²) 一致逼近。 任意 n 含0的乘积精确递推、Mathlib Wallis 极限求同样渐近常数；量词只给构造上界，未声称最佳误差同阶。
- 58–62 exercise h-185c17b38b6955dc: j log(j+1) 与 j(log(j+1))² 两列实际倒数判据，加入常数后前列稠密后列不稠密。 真实一般自然数 log 幂参数，最终比较 log j 与 log(j+1)≤2log j、Cauchy 凝聚及标准 p 级数（代替比较积分），严格增长、趋无穷、有限前缀可删。
- 64–68 exercise h-e294a41d240a27c7: 实际闭包 V=span{1,x,x⁴,x⁹,…} 的 L² 正交残差 h，非零、各允许幂正交、内积 ‖h‖₂²>0；实际 ‖h‖₁>0，一致误差正下界 ‖h‖₂²/‖h‖₁。 任意表外指数的实际有限距离乘积严格正统一下界、平方指数列真实收敛并不含2；闭子空间真实 Hilbert 投影；真实 L¹ 积分正性及内积绝对值的一致范数控制。
- 70–74 exercise h-cb701b407fb4590b: 任意有限指数删去后 C₀ 真稠密性不变，保留常数仍在 C[0,1] 真稠密、删常数则不稠密。 实际任意 Finset 删除，尾部包含于剩余张成空间、倒数和发散，C₀ 闭包夹逼、保留常数相加及零点求值阻碍。

Independent project-local module importing frozen Ch.15 dependency and Mathlib. No shared entry mutation.
