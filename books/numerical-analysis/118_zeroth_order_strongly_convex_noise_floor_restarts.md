# 第一百一十八章 强凸正交无导数梯度的线性率、噪声底与分阶段精度

凸性使第117章从驻点误差转向函数值误差。若进一步强凸，就可以利用平方距离势函数得到几何收敛。本章给出在相关有界噪声下的精确误差底，进一步证明某类噪声确有信息论障碍，并展示如何分阶段提高函数值精度。固定精度的函数值误差在缩小差分间隔时会被放大，因此迭代次数增长本身不足以无限提高准确性；分阶段策略需要协调步长、差分尺度和查询精度。

## 118.1 梯度与距离的联合控制

设 $f:\mathbb R^d\to\mathbb R$ 为 $\mu$-强凸、$L$-光滑函数，$0<\mu\le L$。在整个空间上它有唯一极小点 $x_*$：强凸给出二次下界，保证有限维强制性与存在性；严格凸给出唯一性。设 $g=\nabla f(x)$、$r=x-x_*$，则 $\nabla f(x_*)=0$。

强单调性给 $\langle g,r\rangle\ge\mu\|r\|^2$。另一个关键不等式是 $\langle g,r\rangle\ge \|g\|^2/L$。证明如下：对光滑凸函数 $h(y)=f(y)-g^Ty$，点 $x$ 是全局极小点；在 $x_*$ 处用下降引理得

$$
h(x_*)-h(x)\ge\frac{\|\nabla h(x_*)\|^2}{2L}=\frac{\|g\|^2}{2L}.
$$

故 $\langle g,r\rangle\ge f(x)-f(x_*)+\|g\|^2/(2L)$。再次用对 $f$ 本身的下降引理，自控制误差界 $f(x)-f(x_*)\ge\|g\|^2/(2L)$，得到上述梯度内积界。将强单调与此界取平均：

$$
\langle g,r\rangle\ge\frac\mu2\|r\|^2+\frac1{2L}\|g\|^2.
$$

## 118.2 距离几何收敛及误差底

沿用第116章的正交双点估计 $G_i$（自由迭代，无投影），每次使用新框架，逐次噪声上界为 $\nu$，差分半径为 $\delta$。令

$$
B=L\delta+\sqrt d\nu/\delta,\quad e=L\delta/2+\nu/\delta,\qquad
x_{i+1}=x_i-aG_i,\quad a=\frac{k}{4Ld}.
$$

**定理。** 记 $D_i=\mathbb E\|x_i-x_*\|^2$，则

$$
D_N\le (1-a\mu/2)^N D_0+\frac{4B^2}{\mu^2}+\frac d{L\mu}e^2.
$$

**证明。** 条件期望平方距离恒等式为

$$
\mathbb E_i\|x_{i+1}-x_*\|^2
=\|r_i\|^2-2a\langle r_i,\mathbb E_iG_i\rangle+a^2\mathbb E_i\|G_i\|^2.
$$

用第1节联合界和估计偏差，

$$
-2a\langle r_i,\mathbb E_iG_i\rangle
\le-a\mu\|r_i\|^2-\frac aL\|g_i\|^2
+2aB\|r_i\|.
$$

Young 不等式给 $2B\|r_i\|\le\frac\mu2\|r_i\|^2+2B^2/\mu$。再加入二阶矩界 $2a^2d\|g_i\|^2/k+2a^2d^2e^2/k$，由步长有 $2a^2d/k=a/(2L)$，剩余梯度平方系数非正，可以略去。所以

$$
D_{i+1}\le(1-a\mu/2)D_i+\frac{2aB^2}{\mu}+\frac{2a^2d^2}{k}e^2.
$$

与第116章一样，全局 Lipschitz 梯度的线性增长及估计二阶矩保证由有限初始二阶矩归纳得到有限距离二阶矩。$0<a\mu/2\le1/8$，将递推几何求和，误差项除以 $a\mu/2$ 后为 $4B^2/\mu^2+4ad^2e^2/(k\mu)$，置入 $a$ 即得所求式。

该结论还给出函数误差界 $\mathbb E[f(x_N)-f_*]\le LD_N/2$，因为从全局极小点使用光滑上界。它是最后一次迭代点的保证，不依赖时间平均输出。

## 118.3 目标距离精度与分阶段精度

希望达到 $D_N\le\varepsilon^2$，一种精度选择为

$$
\delta=\frac{\mu\varepsilon}{8L\sqrt d},\qquad
\nu\le\frac{\delta\mu\varepsilon}{8\sqrt d}=\frac{\mu^2\varepsilon^2}{64Ld}.
$$

于是 $B\le\mu\varepsilon/4$，$e\le3\mu\varepsilon/(16\sqrt d)$，误差底不超过

$$
\frac{\varepsilon^2}{4}+\frac{9\mu}{256L}\varepsilon^2<\frac{\varepsilon^2}{2}.
$$

给定已知初始距离平方上界 $D_0\le R^2$，若 $R^2\le\varepsilon^2$ 则可直接返回初点，否则取

$$
N\ge \frac{2}{a\mu}\log(2R^2/\varepsilon^2)
$$

的上取整，利用 $(1-a\mu/2)^N\le e^{-Na\mu/2}$，得到最后迭代点的期望距离平方 $\le\varepsilon^2$。查询次数至多

$$
2k+\frac{16Ld}{\mu}\log(2R^2/\varepsilon^2).
$$

如果函数评价精度可以按阶段调整，不必从第一步起就使用最终所需的最精确函数值。令 $\varepsilon_m=2^{-m}R$，$m=1,2,\ldots$。每阶段采用对应于 $\varepsilon_m$ 的半径和噪声上界，步长不变，阶段长度固定

$$
N_0=\left\lceil\frac{2\log8}{a\mu}\right\rceil.
$$

由上一阶段结束时 $D\le\varepsilon_{m-1}^2=4\varepsilon_m^2$，几何项至多 $(1/8)4\varepsilon_m^2=\varepsilon_m^2/2$，加误差底低于另一半即可归纳。阶段数取 $\lceil\log_2(R/\varepsilon)\rceil$（当 $R>\varepsilon$），总评价次数为 $2kN_0$ 乘阶段数。这是带有限精度证书的分阶段运行，绝不假设缩小差分半径会自动减小真实函数值噪声。若函数噪声只有固定水平，则阶段在不能满足新噪声预算时不再拥有上述新精度的保证。

## 118.4 固定噪声的信息障碍

前节出现误差底不是单纯分析粗糙的结果。下面给出一个一维、全函数值可查询的辨识反例。

**定理（固定绝对误差的一维下界）。** 设 $L>\mu>0$、$\nu>0$。存在两个 $\mu$-强凸、$L$-光滑函数，以及一个共同的函数值观测规则，使得对任意只使用该规则的随机或确定性算法，至少一个真实函数的输出 $\hat x$ 满足

$$
\mathbb E|\hat x-x_*|^2\ge\frac{\nu(L-\mu)}{2L^2}.
$$

**证明。** 置 $m=(L+\mu)/2$、$b=\sqrt{(L-\mu)/(2\nu)}$，并构造

$$
f_\pm(x)=\frac m2x^2\pm\nu\sin(bx).
$$

二阶导数为 $m\mp\nu b^2\sin(bx)$，落在 $[\mu,L]$，故两函数符合假设。共同 oracle 只返回 $m x^2/2$，对任一真实函数的误差都不超过 $\nu$，且对所有位置都满足。两函数满足 $f_-(x)=f_+(-x)$，故极小点为 $x_+$ 与 $-x_+$；由 $f_+'(0)=\nu b>0$、$f_+'(x_+)=0$ 和梯度 Lipschitz 性，

$$
|x_+|\ge \nu b/L=\sqrt{\nu(L-\mu)/2}/L .
$$

算法看到的全部观测对两函数完全相同，所以使用同样的内部随机性可耦合到相同输出分布。对任意输出值 $z$，有 $(|z-x_+|^2+|z+x_+|^2)/2=z^2+x_+^2\ge x_+^2$；取期望说明至少一函数的误差平方不小于 $x_+^2$。证毕。

下界适用于任意自适应查询数，且噪声甚至不需随时间变化。它未声明上节所有维数和条件数因子都是信息论最优。$L=\mu$ 的退化类不在此构造中，因为这时正弦扰动幅度与曲率区间不能同时满足上述条件。

## 习题

<div data-mb-exercise="ch118-ex01">

严格推导第1节联合内积界，包括 $h(y)=f(y)-g^Ty$ 的全局极小点及其下降引理步骤。

</div>

<div data-mb-exercise="ch118-ex02">

保持 $\delta,\nu$ 固定时，用第2节递推计算误差底。若已知 $\mathbb E\|G_i-g_i\|^2$ 能改进，为什么误差底可能也改善？

</div>

<div data-mb-exercise="ch118-ex03">

设 $f(x)=\lambda\|x\|^2/2$、$\nu=0$、$L=\mu=\lambda$，计算随机正交估计下准确的一步距离平方条件期望，并与第2节界比较。

</div>

<div data-mb-exercise="ch118-ex04">

已知初始均方距离不超过 $R^2$，欲实现最后迭代点期望函数误差 $\le\eta$。如何选择第3节中的距离容差及阶段数？说明查询数的对数依赖。

</div>

<div data-mb-exercise="ch118-ex05">

对第4节的两个不可辨识函数，证明还存在至少一个真实函数使输出期望函数误差不小于 $\mu\nu(L-\mu)/(4L^2)$；说明无穷查询为什么也无法排除此障碍。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
