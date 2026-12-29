# #h-de6ede148b58aed0 真随机树归一距离的任意正实数矩

习题 #h-594a6b6fb319fc1a（练习12.4）：对任意实数 r>0，真正均匀带标号树固定两异标签的真实图距离 D_n，E(D_n/√n)^r → 2^(r/2) Γ(1+r/2)。解释并用实际有限概率反例证明分布收敛本身不足以推出矩收敛。

真实有限图树期望以 realUniformTreeMean 定义，不用抽象模型替代。对任意两个指定异标签，实际树重标号双射保留真图距，故原任意 r 实次幂均值一致。对非负实 y 和 r>0，严格积分 ∫_(0,∞) r x^(r−1) 1_(x<y) dx=y^r：原点可能存在幂奇性，通过 Mathlib intervalIntegrable_rpow' 的 r−1>−1 原假设证明真正区间可积，把指标函数积分转到 (0,y)，使用真实 Lebesgue/区间积分等价和实次幂原函数，y=0 也覆盖。有限均匀图树真实积分线性及实际尾的有限和给 E(D_n/√n)^r = ∫ r x^(r−1) P(D_n/√n>x) dx。

在实数正半轴证明实际矩积分函数 AEStronglyMeasurable；复用定理12.2 的实际 Gaussian 尾，原统一可积控制 r e x^(r−1) exp(−x²/2)，对所有 r>0 由 Mathlib integrableOn_rpow_mul_exp_neg_mul_rpow（r−1>−1, p=2, b=1/2）严格可积，包含 0<r<1 的原点奇性与无穷远衰减。实际尾逐 x≥0 收敛，真实 Lebesgue 支配收敛得到极限 integral r x^(r−1) exp(−x²/2) dx。精确复用 Mathlib integral_rpow_mul_exp_neg_mul_rpow（已经通过真正幂与尺度代换证明 Gamma 公式），输入 p=2,q=r−1,b=1/2，实幂倒数及 Gamma_add_one 化为 2^(r/2)Γ(1+r/2)，与原配答采用 u=x²/2 同样真实积分公式。

分布收敛的不足：显式真实有限均匀概率空间 Fin(n+1)，仅标签0 的变量值为 (n+1)^(1/r)，其余恰为0。变量非负，实际有限 CDF 对 x<0 为0、x≥0 为 1−1_(x<该罕见值)/(n+1)，由非负夹逼趋于真正 Dirac(0) 的 Mathlib CDF（全实 x 收敛）。实际 r 次矩对每个 n 恒1，Dirac(0) 的真实测度 r 次矩为0，因此不能收敛到极限分布的矩。表明统一控制不能从单纯分布收敛自动推出。全部原习题和配答结论已验收。
