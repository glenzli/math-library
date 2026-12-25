# 第四十七章　把多个滞后的自相关一起看，为什么会得到卡方检验

单看样本自相关图，偶尔有一根柱子特别高不一定说明序列有系统相关；但是许多滞后的轻微波动加在一起，也可能构成充分的证据。本章先在独立白噪声下证明固定多个滞后的联合正态极限，再说明 Ljung–Box 的有限长度修正从哪里获得一个精确的动机，以及仅有二阶不相关时为什么不能照搬这些临界值。

## 47.1 正滞后积只在完全同一对下共同波动

设 $\varepsilon_t$ 独立同分布、均值零、方差 $\sigma^2\in(0,\infty)$。在 $n$ 个数据上定义

$$
 \widehat\gamma_h=\frac1n\sum_{t=h+1}^n
    (\varepsilon_t-\bar\varepsilon)(\varepsilon_{t-h}-\bar\varepsilon),
 \quad
 \widehat\rho_h=\widehat\gamma_h/\widehat\gamma_0.
$$

方差估计为零时，可以任意定义整组比值；这一事件的概率渐近为零。已知均值为零时也可直接省去减均值。固定最大的正滞后 $m$，只让 $n$ 增长。

**定理 47.1（独立噪声的固定滞后极限）。** 有

$$
 \sqrt n\,(\widehat\rho_1,\ldots,\widehat\rho_m)
 \ \Rightarrow\ N_m(0,I_m).
 \tag{47.1}
$$

因此 Box–Pierce 与 Ljung–Box 两个联合统计量

$$
 Q_{\mathrm{BP}}=n\sum_{h=1}^m\widehat\rho_h^2,\qquad
 Q_{\mathrm{LB}}=n(n+2)\sum_{h=1}^m\frac{\widehat\rho_h^2}{n-h}
$$

都弱收敛到 $\chi_m^2$。不要求创新服从高斯，但这里要求创新独立，不只是互不相关。

**证明。** 考察 $W_t=(\varepsilon_t\varepsilon_{t-1},\ldots,\varepsilon_t\varepsilon_{t-m})$，先在双向独立序列上定义这些有限窗口，再忽略开头有限项的边界影响。两个积的协方差只有当它们用了**完全相同的两个时点**才非零，否则至少一个独立的中心因子只出现一次。正滞后决定了哪一个时点较晚，不存在另一种反序匹配。因此 $\operatorname{Cov}(W_t,W_s)=0$ 对 $t\ne s$ 成立，且 $\operatorname{Cov}(W_t)=\sigma^4 I_m$。乘积的二阶矩只需要两个独立分量各有二阶矩。

给任一个固定的线性组合，按长度 $L$ 保留块再跳过 $m$ 项。固定 $L$ 时，保留块之间独立；用独立块中心极限定理得到归一化后的方差是单项方差的 $L/(L+m)$ 倍。漏掉项的归一化方差不超过该单项方差的 $m/(L+m)+o(1)$ 倍，因为不同时刻不相关。先让 $n\to\infty$、再让 $L\to\infty$，用 $L^2$ 余量控制和 Cramér–Wold 得未中心化的各滞后协方差联合极限。固定滞后下，样本减均值仅增加 $O_p(n^{-1})$ 项，而 $\widehat\gamma_0\to\sigma^2$。最后应用连续映射与 $(n+2)/(n-h)\to1$。

## 47.2 已知均值为零的高斯噪声有精确二阶矩

**命题 47.2（有限长度的动机）。** 若数据独立高斯、真实均值零且未减样本均值，那么每个 $1\le h<n$ 满足

$$
 E\widehat\rho_h=0,\qquad E\widehat\rho_h^2=\frac{n-h}{n(n+2)}.
 \tag{47.2}
$$

不同正滞后的样本自相关在这个模型下不相关。因此 $EQ_{\mathrm{LB}}=m$ 恰好成立；但它的分布并不恰是 $\chi_m^2$。

**证明。** 将观测向量归一化，得到在单位球面均匀的 $U$。设 $A_h$ 的第 $h$ 条上、下斜对角元均为 $1/2$，其余为零，则 $\widehat\rho_h=U^\top A_hU$。独立标准高斯向量的半径与方向独立，半径四次矩为 $n(n+2)$，所以对实对称矩阵 $A,B$，由高斯的四阶配对直接得
$E[(U^\top AU)(U^\top BU)]=[\operatorname{tr}A\operatorname{tr}B+2\operatorname{tr}(AB)]/[n(n+2)]$。这里 $A_h$ 迹为零，$\operatorname{tr}(A_h A_g)=0$ 当 $h\ne g$，而 $\operatorname{tr}(A_h^2)=(n-h)/2$，给结论。该计算不包含估计均值或拟合动态参数的影响。

## 47.3 不相关也可能具有完全不同的尾部刻度

**例 47.3（相邻时点共享波动）。** 令 $\xi_t$ 独立标准高斯，设 $\varepsilon_t=\xi_t\xi_{t-1}$。任何非零滞后的协方差为零，且每项方差一，但序列不独立。第一样本滞后使用的积为 $\xi_t\xi_{t-1}^2\xi_{t-2}$，方差是三而非一。不同时刻这些积仍不相关，因为最新的 $\xi_t$ 只出现一次；它们只有有限范围依赖。因此相同分块证明给 $\sqrt n\,\widehat\rho_1\Rightarrow N(0,3)$。若只检验这一滞后，联合统计量的极限是 $3\chi_1^2$，不能用独立模型的阈值。这也说明未被拒绝的白噪声诊断不等于已经验证了独立或条件方差不变。

## 习题

[查看本章题解](SOLUTIONS.md#第四十七章)

<div data-mb-exercise="ch47-ex01">

**练习 47.1（固定滞后为什么可减样本均值）。** 展开减去 $\bar\varepsilon$ 后的 $\widehat\gamma_h$，对固定 $h$ 证明它与未中心化版本只差 $O_p(n^{-1})$。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2（两种滞后的二阶交叉项）。** 写出 $A_h$ 的非零元及 $\operatorname{tr}(A_hA_g)$。在命题 47.2 的模型中求 $EQ_{\mathrm{BP}}$，与 $EQ_{\mathrm{LB}}$ 比较。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3（估计均值会引入负偏差）。** 若数据独立同方差高斯且减去样本均值，令 $P=I-\mathbf1\mathbf1^\top/n$。用中心化后均匀球向量所在的维数与 $\operatorname{tr}(PA_hP)$，求 $\widehat\rho_h$ 的有限样本期望。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4（已知精确期望不等于知道精确分布）。** 对任何非零样本向量，证明 $|\widehat\rho_h|\le1$，从而说明固定 $n,m$ 时 Ljung–Box 统计量为何不可能恰为 $\chi_m^2$。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5（独立与不相关之间的区别）。** 验证例 47.3 的噪声序列不独立，计算 $E[\varepsilon_t^2\varepsilon_{t-1}^2]$，并证明其非零滞后协方差仍为零。解释这个计算与第一样本滞后的方差膨胀有何关系。

</div>
