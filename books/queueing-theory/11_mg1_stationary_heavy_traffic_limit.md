# 第十一章　M/G/1 的平稳重交通极限

服务器忙到百分之九十九时，等待时间通常比忙到百分之九十八时大得多。第七章的均值公式已经指出，平稳等待的膨胀尺度约为利用率余量的倒数。但只知道平均数，还不知道同一尺度下的等待分布有没有稳定形状。本章固定服务时长分布，只把到达率逐步推近容量，证明重标后的平稳等待趋向一个指数分布。两种证明分别从 Laplace 变换和随机几何和出发，也说明这个结果为何不等同于对任何有限时间拥堵过程的描述。

## 11.1　空余利用率怎样进入等待变换

沿用第七章的先到先服务 M/G/1。服务时长 $S\ge0$ 的分布固定，$m_1=\mathbb E S\in(0,\infty)$。令 $\varepsilon>0$ 为利用率余量，走向 $\varepsilon\downarrow0$ 时取
$$
\rho_\varepsilon=1-\varepsilon,\qquad
\lambda_\varepsilon=(1-\varepsilon)/m_1.
$$
$W_\varepsilon$ 是该负载对应的到达前**平稳**等待，不包含该工单自己的服务时间。记 $m_2=\mathbb E S^2$。

**定理 11.1（重交通指数极限）。** 若 $m_2<\infty$，定义 $\theta=m_2/(2m_1)>0$，则
$$
\varepsilon W_\varepsilon\ \xrightarrow{\ d\ }\ {\rm Exp}(\text{均值 }\theta).
\tag{11.1}
$$
而且 $\mathbb E(\varepsilon W_\varepsilon)=\lambda_\varepsilon m_2/2\to\theta$。

**证明。** 记 $b(s)=\mathbb E e^{-sS}$。因 $(e^{-x}-1+x)/x^2$ 对 $x>0$ 被 $1/2$ 界住且趋于 $1/2$（可把 $e^{-x}-1+x$ 写成两次积分），支配收敛和 $m_2<\infty$ 给
$$
b(s)=1-m_1s+\tfrac12m_2s^2+o(s^2),\qquad s\downarrow0.
$$
在第七章 P–K 公式中取 $s=\varepsilon u$，$u>0$ 固定。变换分子的 $(1-\rho_\varepsilon)s=\varepsilon^2u$；分母是
$$
s-\lambda_\varepsilon+\lambda_\varepsilon b(s)
=\varepsilon^2\bigl(u+\lambda_\varepsilon m_2u^2/2+o(1)\bigr).
$$
故 $\mathbb E e^{-u\varepsilon W_\varepsilon}\to(1+\theta u)^{-1}$，即所求指数变换。由第七章精确均值公式，重标均值一致有界，故 Markov 不等式给重标分布紧性。任一弱收敛子列的极限因变换测试函数有界连续而具有上述变换；第七章的唯一性论证表明它只能是该指数分布。于是整个序列弱收敛，均值的断言则来自精确公式而非只凭弱收敛。

**例题 11.2（平均服务相同，重交通尺度仍不同）。** 若 $S\equiv m_1$，则 $\theta=m_1/2$；若 $S$ 为均值 $m_1$ 的指数时长，则 $m_2=2m_1^2$，有 $\theta=m_1$。两者利用率相同且趋近同一容量时，重标平稳等待的极限均值恰相差一倍。利用率只买到了 $1/\varepsilon$ 的膨胀尺度，不决定其前面的系数。

## 11.2　另一条路径：几何个残余工时

命题 7.5 给表示
$$
W_\varepsilon\ \stackrel{\rm d}=\ \sum_{i=1}^{K_\varepsilon}R_i ,
\qquad \mathbb P(K_\varepsilon=k)=\varepsilon(1-\varepsilon)^k,
$$
其中 $R_i$ 为独立同分布的平衡残余服务时长，和 $K_\varepsilon$ 独立，空和为零。残余分布满足 $\mathbb P(R>t)=m_1^{-1}\int_t^\infty \mathbb P(S>x)\,dx$。因此由 Tonelli 定理，
$$
\mathbb E R=\frac1{m_1}\int_0^\infty x\,\mathbb P(S>x)\,dx=\theta.
$$
而 $\mathbb P(\varepsilon K_\varepsilon>x)=(1-\varepsilon)^{\lfloor x/\varepsilon\rfloor+1}\to e^{-x}$（$x\ge0$）。尤其 $K_\varepsilon$ 依概率趋于无穷。把所有 $\varepsilon$ 的表示放在使用同一列 $R_i$ 的概率空间上，大数定律给 $k^{-1}\sum_{i=1}^kR_i\to\theta$ 几乎处处；把 $k$ 换成 $K_\varepsilon$ 仍依概率趋于 $\theta$：先排除样本均值在充分大 $k$ 上还有超差的一小部分路径，再排除 $K_\varepsilon$ 过小的一小部分事件。$K_\varepsilon=0$ 时可任意约定该均值，因为其概率 $\varepsilon$ 趋零。最后用 Slutsky 定理，得到 $\varepsilon K_\varepsilon$ 与残余均值乘积的同一个指数极限。

这个证明告诉我们：在重交通下，不只是旧工时单项变长，前面还有许多份残余工时。同时它给出有限二阶矩假设的作用：若 $m_2=\infty$，残余均值便无限。将 $R$ 先截断为 $R\wedge M$，仍可对截断和作上述同样的极限；其极限均值 $\mathbb E(R\wedge M)$ 随 $M$ 发散。因此对任意有限 $x\ge0$，
$$
\limsup_{\varepsilon\downarrow0}\mathbb P(\varepsilon W_\varepsilon\le x)
\le 1-e^{-x/\mathbb E(R\wedge M)}
$$
对每个有正均值的截断成立。令 $M\to\infty$ 得左边为零，故这一重标量在无限二阶矩时依概率趋于无穷，而不是具有一个有限尺度的同形指数极限。

## 11.3　看分位数而不只看均值

若 $\mathbb E S^2<\infty$，对任意固定 $a>0$，由极限分布连续，
$$
\mathbb P(W_\varepsilon>a/\varepsilon)\longrightarrow e^{-a/\theta}.
$$
对固定分位水平 $q\in(0,1)$，设 $w_\varepsilon(q)=\inf\{w:\mathbb P(W_\varepsilon\le w)\ge q\}$，则
$$
\varepsilon w_\varepsilon(q)\longrightarrow-\theta\log(1-q).
$$
理由是在极限分位点的任意小左右邻域，连续严格递增的指数分布函数分别小于和大于 $q$。对这两个固定阈值应用分布收敛，便将重标分位数夹在两者之间。以上收敛先对每个负载取到相应平稳分布，再令负载逼近容量；它不自动给出任意初始空系统在某个固定时间后的等待近似。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 服务时间为率 $\mu$ 的指数分布。由第七章的变换给出有限 $\varepsilon$ 时 $\varepsilon W_\varepsilon$ 的完整分布（包括零点质量），并核对它的极限。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 固定平均服务时长 $m_1$，比较确定性与指数服务在重交通下的 $0.9$ 分位数首项。为什么只给出平均服务时长不足以算这一项？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 若更有 $m_3=\mathbb E S^3<\infty$，用随机和表示计算 $\operatorname{Var}(\varepsilon W_\varepsilon)$ 并取极限。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 证明若 $m_1<\infty$、$m_2=\infty$，则对每个稳定负载 $\lambda>0$ 平稳等待的均值都为无穷。解释这与本章的缩放发散为何是不同断言。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 给定 $a>0$，求重交通下等待超过 $a/\varepsilon$ 的极限概率。若把阈值改为固定常数 $M>0$，解释为什么超过它的概率趋于一，而不是得到 $e^{-M/\theta}$。

</div>
