# 第二十八章　用通量残差和谱间隙缩窄首特征值区间

前一章的投影常数方法为所有有效离散编号同时提供上下界，它不需要知道各个特征值之间的距离，但当某些模态已经近似得相当精确时，统一的全空间常数可能太保守。另一种思路是检查某一个具体近似振型到底违反连续特征方程多少，再从残差推导谱的信息。这与第十四章从通量不平衡检查普通 Poisson 解的办法相似，只不过现在激励是未知模态本身乘以近似特征值。首先我们会得到“附近至少有一个特征值”的证书，再用已知的第二个特征值下界判断并缩窄首谱区间。这两种保证的区别很重要：小残差不是特征值编号的证明，而验证过的谱间隙正是弥补这一缺口的信息。

## 28.1 连续弱残差与能量对偶范数

仍设 $V=H_0^1(\Omega)$，连续特征值与归一化特征函数为 $(\lambda_j,u_j)$。给定任意 $w\in V$、$\|w\|_0=1$，取 Rayleigh 商 $\mu=a(w,w)>0$。定义作用在整个连续空间上的残差
$$
 r(v)=a(w,v)-\mu(w,v)_0,\qquad
 \delta=\sup_{v\in V\setminus\{0\}}\frac{|r(v)|}{\|v\|_a}.
$$
若 $w$ 是一个有限元特征函数且 $\mu$ 是其一致质量特征值，那么 $r$ 在全部离散检验函数上为零，但不一定在所有连续检验函数上为零。这里必须使用连续空间中的对偶范数，而不是只算出零离散方程残差后立即宣称谱精确。

**命题 28.1（残差的谱展开）。** 令 $c_j=(w,u_j)_0$，则
$$
 \delta^2=\sum_j\frac{(\lambda_j-\mu)^2}{\lambda_j}|c_j|^2
         =\mu^2\sum_j\frac{|c_j|^2}{\lambda_j}-\mu .
$$

**证明。** 能量 Riesz 表示元为 $z=w-\mu Tw$（$T$ 为第二十五章的 Poisson 解算子），因为 $r(v)=a(z,v)$。Cauchy–Schwarz 并在 $z\ne0$ 时选 $v=z$，给 $\delta=\|z\|_a$，$z=0$ 时等式也成立。由 $Tu_j=\lambda_j^{-1}u_j$，
$$
 z=\sum_j(1-\mu/\lambda_j)c_j u_j.
$$
应用能量范数的谱展开，得到第一个恒等式。展开平方，利用 $\sum_j|c_j|^2=1$、$\sum_j\lambda_j|c_j|^2=\mu$，即得第二式。所有涉及的和均有限，因为 $w\in V$ 且 $\lambda_1>0$。

## 28.2 怎样通过守恒通量核实残差大小

取任意 $q\in H(\operatorname{div},\Omega)$，即向量场及其分布散度均属于 $L^2$。对 $v\in V$ 有 Green 公式 $\int_\Omega q\cdot\nabla v=-\int_\Omega(\operatorname{div}q)v$，不产生边界项，因为 $v$ 的迹为零。因此
$$
 r(v)=(\nabla w-q,\nabla v)_0+(-\operatorname{div}q-\mu w,v)_0.
$$
其中向量内积按分量积分。若已知可靠 Poincaré 常数上界 $C_P$，满足 $\|v\|_0\le C_P\|v\|_a$，就得到如下残差证书。

**命题 28.2（通量给出的对偶残差上界）。** 对任意上述 $q$，
$$
 \delta\le \rho(q):=
 \|\nabla w-q\|_{L^2(\Omega)}
 +C_P\|\operatorname{div}q+\mu w\|_0.
$$
若 $q$ 满足精确平衡条件 $\operatorname{div}q=-\mu w$，则
$$
 \delta\le\|\nabla w-q\|_{L^2(\Omega)}.
$$
并且在所有精确平衡通量中，右端最小值恰为 $\delta$。

**证明。** 对残差表示中的两项分别使用 Cauchy–Schwarz 与 Poincaré 不等式，然后对非零检验函数取上确界，得到前两个上界。为说明最后的最优性，取 $\widetilde q=\mu\nabla Tw$。它属于 $H(\operatorname{div},\Omega)$，因为 $Tw$ 的弱方程蕴含 $\operatorname{div}\nabla Tw=-w\in L^2$。所以 $\widetilde q$ 满足精确平衡，且
$$
 \|\nabla w-\widetilde q\|_{L^2}
 =\|w-\mu Tw\|_a=\delta.
$$
另一方面任意精确平衡通量都给大于等于 $\delta$ 的上界，因此取得最小值。

实际中通常不会为估计残差再精确求一次连续 Poisson 问题；可用 Raviart–Thomas 等散度相容有限元构造足够准确的平衡通量。若只保证近似平衡，则保留第二项即可。还要注意 Poincaré 常数必须是有效上界，例如前章已经得到的首特征值正下界可以用来估计 $C_P$，不能错误地使用首特征值上界的倒数平方根。

## 28.3 附近至少有一个真实特征值

若已计算出上界 $\delta\le\rho$，令 $\epsilon=\rho/\sqrt\mu$。

**定理 28.3（不指定编号的谱夹逼）。** 若 $0\le\epsilon<1$，则至少有一个连续特征值 $\lambda_j$ 满足
$$
 \frac{\mu}{1+\epsilon}\le\lambda_j\le
 \frac{\mu}{1-\epsilon}.
$$

**证明。** 由命题 28.1，将残差平方除以 $\mu$ 后可写为
$$
 \frac{\delta^2}{\mu}
 =\sum_j p_j\left(1-\frac{\mu}{\lambda_j}\right)^2,\qquad
 p_j=\frac{\lambda_j|c_j|^2}{\mu}.
$$
各 $p_j\ge0$，且其和为一。因此至少有一个带正权重的编号满足 $|1-\mu/\lambda_j|\le\epsilon$；否则所有正权重项均严格大于 $\epsilon^2$，加权平均也严格大于 $\epsilon^2$，与残差上界冲突。因为 $\lambda_j>0$、$1-\epsilon>0$，这个不等式等价于给出的区间。

该证书不指定 $j$。即使 $w$ 恰好为第二个归一化特征函数，残差也为零，其 Rayleigh 商就是第二个特征值，完全满足本定理。只有额外验证其他编号不会位于这一范围内，或者证明目标首谱位置，才能把这个区间用于指定编号，不能靠计算程序输出的编号替代连续谱的证据。

## 28.4 已知第二个特征值下界时，首谱的二次精化

现在假设有一个严格大于 $\mu$ 的数 $\beta$，且已经验证 $\beta\le\lambda_2$。这可以由前章的投影常数证书得到，也可由模型的精确谱、独立严格估计等得到。在这种情况下 $\lambda_1\le\mu<\beta\le\lambda_2$，首特征值必为简单，因为按重数计的 $\lambda_2$ 已严格大于它。我们不再需要使用本章上一节的相对残差小于一的假设。

**定理 28.4（首谱的残差平方下界）。** 若 $\|w\|_0=1$、$\mu=\mathcal R(w)$、$\delta\le\rho$，且 $\mu<\beta\le\lambda_2$，则
$$
 \frac{\mu}{1+\dfrac{\beta\rho^2}{\mu(\beta-\mu)}}
 \le\lambda_1\le\mu.
$$
特别地，当 $\mu$ 与 $\beta$ 保持正的距离时，证书的宽度可以由残差平方量控制。

**证明。** 定义 $b=\sum_j |c_j|^2/\lambda_j$。由命题 28.1 得 $b=(\mu+\delta^2)/\mu^2$。对每个编号，
$$
 \frac{(\lambda_j-\lambda_1)(\lambda_j-\beta)}{\lambda_j}\ge0,
$$
因为 $j=1$ 时为零，而 $j\ge2$ 时 $\lambda_j\ge\beta$。乘以 $|c_j|^2$ 求和并展开分子，得到
$$
 0\le\mu-(\lambda_1+\beta)+\lambda_1\beta b.
$$
因此 $\lambda_1(\beta b-1)\ge\beta-\mu$。其中
$$
 \beta b-1=\frac{\beta-\mu}{\mu}
              +\frac{\beta\delta^2}{\mu^2}>0.
$$
于是除以正分母，
$$
 \lambda_1\ge
 \frac{\mu}{1+\beta\delta^2/(\mu(\beta-\mu))}
 \ge
 \frac{\mu}{1+\beta\rho^2/(\mu(\beta-\mu))}.
$$
最后，首 Rayleigh 极小值原理给 $\lambda_1\le\mu$。

如果没有验证 $\beta>\mu$，上述分母的正性、谱中除第一项的符号都可能无法保证。此时不应强行使用这个公式，而应先回到前章的编号严格下界（对第二个及更高编号）、进一步细化近似，或者仅使用不指定编号的谱夹逼结果。这样才能区分已经严格证明的下界与仅凭经验推测的首谱位置。

## 28.5 一个可以手算的通量证书

取区间 $(0,1)$ 上的两等分保形线性元，令 $\phi(x)=2x$（$x\le1/2$）、$\phi(x)=2(1-x)$（$x\ge1/2$）。由前章计算，$\|\phi\|_0^2=1/3$、$\|\phi\|_a^2=4$。所以 $w=\sqrt3\,\phi$ 已归一化，$\mu=12$。

令通量在左半区间为 $q(x)=\sqrt3(3-12x^2)$，右半区间由 $q(x)=-q(1-x)$ 定义。它是连续的分片多项式，且导数恰为 $-\mu w$。左半区间上 $w'(x)-q(x)=\sqrt3(12x^2-1)$，右半区间对应平方量对称。精确计算得到
$$
 \rho^2=\int_0^1|w'-q|^2
       =6\int_0^{1/2}(12x^2-1)^2\,dx=\frac{12}{5}.
$$
已知该区间第二特征值为 $4\pi^2>36$，故可选经严格验证的下界 $\beta=36>12$。定理 28.4 给
$$
 \frac{12}{1+36(12/5)/(12(36-12))}=\frac{120}{13}
 \le\lambda_1\le12.
$$
虽然只有一个内部自由度，此方法也给出了严格首谱区间。真实值 $\pi^2$ 位于其中。若再细化网格、重建更精确的通量，通常可大幅缩窄区间；但每一步都应重新检查残差范数和相邻谱下界。

进一步阅读：Vejchodský, [Three methods for two-sided bounds of eigenvalues — a comparison](https://arxiv.org/abs/1602.08961)，讨论有限元特征值两侧估计与通量构造；[Flux reconstructions in the Lehmann–Goerisch method](https://arxiv.org/abs/1801.02561) 给出散度相容通量重建的其他方法。本章的谱夹逼和首谱平方下界直接由残差谱展开推导，并未调用完整的 Lehmann–Goerisch 算法。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　混合两个精确模态的残差。** 若 $\lambda_1=2$、$\lambda_2=5$，取 $w=(u_1+u_2)/\sqrt2$。计算 $\mu$ 与 $\delta^2$，验证命题 28.1 的两种表达式一致。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　为什么小残差不指定编号。** 令 $w=u_3$ 为归一化第三特征函数，且 $\lambda_3>\lambda_1$。求 $\mu,\delta$ 以及定理 28.3 的区间；解释为何它不能作为首特征值区间。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　谱间隙证书能否取等？** 使用习题 28.1 的两个模态的数据，设 $\beta=\lambda_2=5$、$\rho=\delta$，计算定理 28.4 的首谱下界。证明当试探函数只由前两个不同特征值的模态组成且 $\beta=\lambda_2$、$\rho=\delta$ 时，该下界一般取等，只要 $\mu<\lambda_2$。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　严格检查不完全平衡通量。** 已知 $\mu=10$、可信 Poincaré 常数上界 $C_P=1/3$，某通量与梯度的差范数为 $0.2$、散度平衡误差范数为 $0.3$，又已验证 $\lambda_2\ge30$。求残差上界与首谱下界。若错误丢弃第二项，会出现何种逻辑问题？

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　一维手算通量为何最优。** 核验第 28.5 节构造的通量满足精确平衡，并证明 $w'-q$ 是某个 $H_0^1(0,1)$ 函数的导数。由此说明该例中通量上界就是连续残差范数本身。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
