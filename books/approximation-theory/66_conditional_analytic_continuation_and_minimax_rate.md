# 第六十六章　条件稳定的解析延拓与最坏误差数量级

从内圈数据恢复更外层的解析函数值时，高阶项的噪声被放大，因而该逆问题不能具有普通的统一 Lipschitz 稳定性。但是若知道真实函数在足够大的圆盘中受某个给定常数控制，就能够在较内的目标圆上得到条件性的幂式稳定界。下面用三圆不等式证明该指数，再构造无法区分的解析函数给出最坏情形下界，最后通过前一章的离散 Taylor 方法得到与该下界相匹配的恢复数量级。

## 66.1 三圆不等式

设 $0<r<s<R$，$f$ 在闭圆盘 $D_R$ 的邻域全纯，记 $M(t)=\max_{|z|=t}|f(z)|$。若 $f\equiv0$，以下结论显然；否则 $M(t)>0$ 对 $t>0$ 成立。令

$$
\theta=\frac{\log(R/s)}{\log(R/r)}\in(0,1).
$$

我们证明

$$
M(s)\le M(r)^\theta M(R)^{1-\theta}.
$$

为避免直接使用多值的 $z^{-\lambda}$，取整数 $a$ 和正整数 $b$，对环域 $r\le|z|\le R$ 内的全纯函数 $f(z)^b z^{-a}$ 使用最大模原理，得

$$
M(s)^b s^{-a}\le\max(M(r)^b r^{-a},M(R)^b R^{-a}).
$$

取正的 $b$ 次根，令有理数 $a/b$ 趋向 $\lambda=(\log M(R)-\log M(r))/\log(R/r)$，由连续性

$$
M(s)s^{-\lambda}\le
M(r)r^{-\lambda}=M(R)R^{-\lambda}.
$$

整理对数即得所求三圆不等式。这一论证不需要 $f$ 在环域内无零点，因为整个过程使用的是全纯函数的最大模原理，而非对 $\log f$ 选单值分支。

## 66.2 条件稳定性及指数的锐性

令 $\mathcal F_M$ 为在 $D_R$ 的邻域全纯，并在其中满足 $\|f\|_{D_R}\le M$ 的所有复值函数（范数取 $D_R$）。若 $f,g\in\mathcal F_M$ 且 $\|f-g\|_{D_r}\le\varepsilon$，则对 $f-g$ 使用三圆不等式与最大模原理，得到

$$
\|f-g\|_{D_s}\le (2M)^{1-\theta}\varepsilon^\theta.
$$

因此在这个有界函数类中，解析延拓具有条件 Hölder 稳定性。这里指数 $\theta<1$，不是一般的 Lipschitz 稳定性。

这个指数精确反映了幂函数的不适定性。取 $M>0$、$0<\varepsilon<M$，令

$$
k=\left\lceil\frac{\log(M/\varepsilon)}{\log(R/r)}\right\rceil.
$$

考虑两个函数 $f_\pm(z)=\pm M(z/R)^k$。二者均属于 $\mathcal F_M$，且在整个采样圆 $|z|=r$ 上满足 $|f_\pm(z)|=M(r/R)^k\le\varepsilon$。因此即使可以观测整条圆周，但观测噪声逐点不超过 $\varepsilon$，数据恒为零也可能同时来自这两个不同函数。任何恢复规则面对同一个数据只能给出同一个输出 $g$；由三角不等式，

$$
\max(\|f_+-g\|_{D_s},\|f_--g\|_{D_s})\ge M(s/R)^k.
$$

又 $k\le \log(M/\varepsilon)/\log(R/r)+1$，所以

$$
M(s/R)^k\ge\frac sR\,M^{1-\theta}\varepsilon^\theta.
$$

这证明在固定半径关系和先验界下，不能统一用更大的 Hölder 指数替换 $\theta$；若提出任何恢复算法，在最坏允许噪声下也至少有该量级的误差。

## 66.3 有限采样自身的不可辨识性

即使噪声为零，如果只利用 $N$ 个采样点 $r\omega^j$，仍存在不能区分的函数。具体取

$$
h(z)=M\frac{z^N-r^N}{R^N+r^N}.
$$

在 $D_R$ 内有 $|h(z)|\le M$，且在采样节点恰为零。因此 $\pm h$ 产生完全相同的有限采样数据。目标圆 $|z|=s$ 上，当 $z^N=-s^N$ 时有 $|z^N-r^N|=s^N+r^N$，达到三角不等式的上界。相同数据下的任何输出都必须有最坏误差至少

$$
\|h\|_{D_s}=M\frac{s^N+r^N}{R^N+r^N}.
$$

这一有限采样下界与噪声下界不同，即使允许噪声为零也成立。若噪声 $\varepsilon>0$，两种下界可以同时作为所有恢复规则的必要误差下限；它们不自动等于某个具体规则的最坏误差精确值。

## 66.4 离散 Taylor 方法达到相同指数

现在使用第65章的离散 Taylor 系数估计。记 $\alpha=r/R\in(0,1)$、$\sigma=s/R\in(\alpha,1)$、$\kappa=s/r>1$，则 $\theta=\log(1/\sigma)/\log(1/\alpha)$。选恢复次数

$$
m=\left\lfloor\frac{\log(M/\varepsilon)}{\log(R/r)}\right\rfloor,\qquad
N=m+1.
$$

由于 $0<\varepsilon<M$，$m\ge0$ 且 $N\ge1$。由第65章的误差式，

$$
\|f-\widehat P_m\|_{D_s}
\le\frac M{1-\sigma}\left(\sigma^{m+1}
+\frac{\alpha^{m+1}}{1-\alpha^{m+1}}\right)
+\varepsilon\frac{\kappa^{m+1}-1}{\kappa-1}.
$$

写 $L=\log(M/\varepsilon)/\log(1/\alpha)$，则 $m\le L<m+1$，因此 $\sigma^{m+1}\le\sigma^L=(\varepsilon/M)^\theta$，且 $\alpha^{m+1}\le\sigma^{m+1}$；又 $1-\alpha^{m+1}\ge1-\alpha$。因此前两项之和至多

$$
\frac{1+(1-\alpha)^{-1}}{1-\sigma}M^{1-\theta}\varepsilon^\theta.
$$

最后的噪声项利用 $\kappa^{m+1}\le\kappa^{L+1}=\kappa(M/\varepsilon)^{1-\theta}$，得不超过

$$
\frac{\kappa}{\kappa-1}M^{1-\theta}\varepsilon^\theta.
$$

两界合并，得到

$$
\|f-\widehat P_m\|_{D_s}\le
C(r,s,R)M^{1-\theta}\varepsilon^\theta,
\quad C(r,s,R)=\frac{1+(1-\alpha)^{-1}}{1-\sigma}
+\frac{\kappa}{\kappa-1}.
$$

所以只需大约 $\log(M/\varepsilon)/\log(R/r)$ 个均匀采样点，就能达到 66.2 的任何算法无法改善的最坏误差幂指数。这里匹配的是关于噪声 $\varepsilon\to0$ 的数量级（常数依赖半径），不是精确的最小最坏误差常数。若采样点数事先固定且不足，还必须计及 66.3 的独立不可辨识性下界。

## 66.5 习题

<div data-mb-exercise="ch66-ex01">

用最大模原理及有理指数逼近独立证明三圆不等式，并说明为什么没有要求 $f$ 在环域内无零点。

</div>

<div data-mb-exercise="ch66-ex02">

设 $f,g$ 属于给定先验上界的解析函数类，推导条件 Hölder 稳定界；利用两个符号相反的单项式证明该误差指数无法统一提高。

</div>

<div data-mb-exercise="ch66-ex03">

推导只有 $N$ 个均匀采样点时的无噪声最坏误差下界，明确构造两个无法区分的函数。

</div>

<div data-mb-exercise="ch66-ex04">

取 $r=1/2,s=1,R=2,M=1$。求 $\theta$ 和本章给出的两个数量级界常数，并在 $\varepsilon=1/256$ 时计算建议的 $m,N$。

</div>

<div data-mb-exercise="ch66-ex05">

按选取的 $m=\lfloor\log(M/\varepsilon)/\log(R/r)\rfloor,N=m+1$，重新推导离散 Taylor 恢复的上界。解释这个结论与只用连续三圆不等式有所不同。

</div>

[本章习题解答](SOLUTIONS.md#第六十六章)
