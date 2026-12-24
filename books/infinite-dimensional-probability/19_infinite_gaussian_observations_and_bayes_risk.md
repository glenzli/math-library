# 第十九章　读完无穷多个带噪坐标，误差能降到多少

一台仪器给出许多振型的带噪读数。弱振型的原始能量不大，仪器却可能对它们衰减得更厉害。把一张有限维协方差矩阵越写越大，并不能保证极限还是一个合法的随机向量：信号可以平方可和，白噪声却几乎处处不平方可和。本章把两者放回各自的空间，先从高斯残差的独立性构造整个后验，再从误差的平方和看出，多读一些坐标到底对估计有多少帮助。

## 19.1 把信号和读数放在不同的空间里

设 $H=\ell^2$，坐标方差 $\lambda_j>0$ 且 $\sum_{j\ge1}\lambda_j<\infty$。令 $(Z_j)_{j\ge1}$、$(\xi_j)_{j\ge1}$ 两组标准实正态变量合起来相互独立。信号和观测的生成方式是
$$
 X_j=\sqrt{\lambda_j}\,Z_j,\qquad
 Y_j=b_j X_j+\sigma_j \xi_j,\qquad j=1,2,\ldots ,
 \tag{19.1}
$$
其中 $b_j\in\mathbb R$、$\sigma_j>0$ 均为有限常数。由 Tonelli，$E\sum_j X_j^2=\sum_j\lambda_j<\infty$，所以 $X\in H$ 几乎必然。但 $Y$ 从一开始就是乘积 Borel 空间 $\mathbb R^{\mathbb N}$ 里的读数，没有预设其平方和有限。即使 $b_j=1$，把 $\sigma_j$ 全设为一也没有问题；此时不能把 $\xi$ 当作取值于 $H$ 的白噪声。

记每个坐标的信噪比、剩余方差比例和被观测解释的比例分别为
$$
 q_j=\frac{b_j^2\lambda_j}{\sigma_j^2},
 \qquad r_j=\frac1{1+q_j},\qquad a_j=1-r_j.
 \tag{19.2}
$$
设 $\tau_j^2=b_j^2\lambda_j+\sigma_j^2$，$k_j=b_j\lambda_j/\tau_j^2$。数据值 $y$ 给出的坐标估计是 $m_j(y)=k_jy_j$。系数的正负随 $b_j$ 变化，风险则只依赖 $b_j^2$。若 $b_j=0$，则读数纯属噪声，$m_j=0$，原方差原封不动。

## 19.2 构造条件律，而非只列出条件边际

**定理 19.1（全观测高斯后验）。** 在模型（19.1）下，$m(Y)=(m_j(Y))_j$ 几乎必然在 $H$ 中。给定全序列 $Y=y$ 后，$X$ 的条件律可取为 $m(y)+U$ 的法律，其中 $U$ 是与 $Y$ 独立的中心高斯随机元，坐标相互独立且有方差
$$
 v_j=\lambda_j r_j.
 \tag{19.3}
$$
这里的表述对数据的边缘律几乎处处成立；在任何使 $m(y)\in H$ 的数据值上，可用同一个平移公式指定这个版本。

**证明。** 令 $U_j=X_j-k_jY_j$。在一维上直接算得
$$
 \operatorname{Cov}(U_j,Y_j)=b_j\lambda_j-k_j\tau_j^2=0,\qquad
 E U_j^2=\lambda_j-k_j^2\tau_j^2=\lambda_j r_j.
$$
因为每对 $(U_j,Y_j)$ 联合高斯，两条坐标变量零协方差就独立；不同 $j$ 来自独立的输入。任意有限坐标集上的 $U$ 与任意有限坐标集上的 $Y$ 因而独立。对两边的柱集分别用生成类定理，独立性推广到完整序列。又有 $E m_j(Y)^2=k_j^2\tau_j^2=\lambda_j a_j$，所以 $E\|U\|^2$ 与 $E\|m(Y)\|^2$ 都不超过 $\sum_j\lambda_j$，两序列都在 $H$ 中几乎必然成立。

$m$ 取 $H$ 中的值是可测条件：等价于所有坐标有限平方和有统一有限上界；在此集合上，$m$ 是有限截断的范数极限，补集可设为零。若 $\nu_U$ 是 $U$ 的律，则 $y\mapsto\int 1_A(m(y)+u)\nu_U(du)$ 对每个 Borel 集 $A\subset H$ 可测。由于 $X=m(Y)+U$，独立性和 Fubini 说明把此函数在任意数据事件上积分恰好给出该事件与 $X\in A$ 的联合概率。这就核实了条件律，而不只是核实它的部分坐标。

## 19.3 重建误差和读数截断

**定理 19.2（平方损失的最小 Bayes 风险）。** 对任意平方可积的 $H$ 值数据估计量 $T(Y)$，有
$$
 E\|X-T(Y)\|^2
 =\sum_{j\ge1}v_j+E\|m(Y)-T(Y)\|^2.
 \tag{19.4}
$$
只看前 $N$ 个读数时，最小风险 $R_N$ 与全观测风险 $R_\infty$ 相差
$$
 R_N=\sum_{j\le N}v_j+\sum_{j>N}\lambda_j,\qquad
 R_N-R_\infty=\sum_{j>N}\lambda_j a_j.
 \tag{19.5}
$$

**证明。** 误差拆成 $U+[m(Y)-T(Y)]$。其交叉项可积，并且先条件于 $Y$ 后，因 $EU=0$ 与独立性而为零。得到（19.4）。若估计量的风险有限，它自动平方可积，因为 $X$ 已平方可积。只看前 $N$ 个读数时，前段的条件均值不变，其余 $X_j$ 独立于这段数据而有零均值。对应残差的前段方差为 $v_j$，后段仍为 $\lambda_j$，重复同样的正交分解即可。

因此截断丢失的不是尾部全部能量，而是尾坐标本来能被数据解释的那一部分。一个方差大却完全看不见的方向会抬高总风险，但再读取这个方向也不能缩小截断缺口。

## 19.4 小噪声何时仍留下误差

设所有噪声尺度一同缩小，即 $\sigma_j=\varepsilon s_j$，其中 $s_j>0$ 固定。若 $b_j\ne0$，则 $r_j\to0$；若 $b_j=0$，则 $r_j=1$ 不变。$v_j\le\lambda_j$，故由控制收敛，
$$
 \lim_{\varepsilon\downarrow0}R_\infty(\varepsilon)
 =\sum_{\{j:b_j=0\}}\lambda_j.
 \tag{19.6}
$$
这描述在所给先验下平均的重建误差，不是对任意确定输入的统一风险承诺。

**例题 19.3（衰减振型的重建速率）。** 取 $\lambda_j=j^{-p}$、$b_j=j^{-\kappa}$、$\sigma_j=\varepsilon$，其中 $p>1$、$\kappa\ge0$。令 $J=\lfloor\varepsilon^{-2/(p+2\kappa)}\rfloor$。记 $\asymp$ 为两侧之比被与 $\varepsilon$ 无关的正常数夹住。在小噪声下，
$$
 v_j=\frac{\varepsilon^2 j^{2\kappa}}{1+\varepsilon^2 j^{p+2\kappa}},\qquad
 R_\infty(\varepsilon)\asymp
 \varepsilon^{\,2(p-1)/(p+2\kappa)}.
 \tag{19.7}
$$
$j\le J$ 时分母介于一和二之间，这段贡献与 $\varepsilon^2J^{1+2\kappa}$ 同阶；$j>J$ 时分母与 $\varepsilon^2 j^{p+2\kappa}$ 同阶，贡献与 $\sum_{j>J}j^{-p}\asymp J^{1-p}$ 同阶。代入 $J$，两段给同一个指数。将衰减加重（增大 $\kappa$）会降低恢复速率，但不会带来像 $b_j=0$ 那样的永久误差。

本章算出的是后验的平方能量。它可能很小，但 [第二十章](20_gaussian_posterior_equivalence_and_information.md) 表明，任意固定非零噪声下，后验仍可能落在先验的一个零测集里；这两句话不矛盾。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 在一个坐标上取 $\lambda=4$、$b=-2$、$\sigma=2$。求给定读数 $y$ 的条件均值、条件方差，以及未看读数前这个条件均值本身的方差。核对总方差分解。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 取 $\lambda_j=2^{-j}$、$\sigma_j=\sqrt{\lambda_j}$。奇数坐标上 $b_j=0$，偶数坐标上 $b_j=1$。求 $R_\infty$ 与 $E\|m(Y)\|^2$。如果所有噪声尺度再乘 $\varepsilon$，求小噪声风险极限。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 设 $b_j=\sigma_j=1$，先验方差任取正文假设下的序列。说明 $Y\notin\ell^2$ 几乎必然，但 $m(Y)\in\ell^2$ 几乎必然。为何不必把数据空间改成信号空间？

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 当 $\lambda_j=2^{-j}$、$q_j=3$ 对所有 $j$ 成立时，读完前 $N$ 个数据的风险是多少？要使它与全观测风险的差不超过 $1/100$，最少读几个坐标？

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 在例题 19.3 中取 $p=4$、$\kappa=1$。不仅求风险的阶，还证明 $R_\infty(\varepsilon)/\varepsilon$ 的极限存在并求它。

</div>
