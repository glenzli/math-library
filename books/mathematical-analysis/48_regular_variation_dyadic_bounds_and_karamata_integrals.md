# 第四十八章　正则变动的尺度界与 Karamata 积分

幂函数乘以对数型因子后，通常不再与原幂函数保持常数倍等价，但尺度变换下的函数值比仍可具有确定的极限。正则变动以该尺度比的极限刻画渐近结构。本章讨论最终非减的正则变动函数，建立紧比例区间上的一致收敛、二进尺度估计及 Karamata 积分公式的相应版本。

## 48.1　尺度比与紧区间一致收敛

若函数 $U$ 定义于某个正半轴的尾部且最终取正值，且对每个 $t>0$，
$$
                      \frac{U(tx)}{U(x)}\longrightarrow t^\rho
                      \quad(x\to\infty),
 \tag{48.1}
$$
称 $U$ 在无穷远**正则变动**，指数为 $\rho$。其中 $\rho=0$ 的函数称为慢变。等价地写 $U(x)=x^\rho L(x)$，则 $L(tx)/L(x)\to1$ 对每个 $t$ 成立。典型慢变因子是 $(\log x)^\beta$：因为 $\log(tx)=\log x+\log t$，当 $x\to\infty$ 时，$\log t/\log x\to0$。

本章讨论最终非减的 $U$；此时 $\rho\ge0$，因为 $t>1$ 时式（48.1）的左侧至少为 $1$。以下利用最终非减性加强式（48.1）的逐点收敛结论。

**引理 48.1（紧尺度区间上的一致收敛）。** 在 $0<a\le t\le b<\infty$ 上，式（48.1）的一致误差趋零。

**证明。** 对每个足够大的 $x$（使 $ax$ 及 $x$ 均处于最终非减的正值域），尺度比作为 $t$ 的函数非减，极限 $t^\rho$ 连续。选取有限分割，使极限函数在每个子区间上的振荡小于给定容许误差。利用节点数有限，选取统一的 $x$ 下界，使比值在这些点都足够接近极限。由单调性使用各子区间的端点值夹逼尺度比，再由极限函数的振荡估计，得到一致收敛。其论证与第42章分布函数的一致收敛判据中的有限分割估计相同。

## 48.2　二进尺度估计

**引理 48.2（单调正则变动函数的二进尺度界）。** 任给 $\varepsilon>0$，存在 $x_0,C>0$，使当 $x\ge x_0$、$t\ge1$，
$$
 C^{-1}t^{\rho-\varepsilon}\le\frac{U(tx)}{U(x)}
                          \le Ct^{\rho+\varepsilon}.
 \tag{48.2}
$$
若 $0<t\le1$ 且 $tx\ge x_0$，则相应地
$$
 C^{-1}t^{\rho+\varepsilon}\le\frac{U(tx)}{U(x)}
                          \le Ct^{\rho-\varepsilon}.
 \tag{48.3}
$$

**证明。** 对充分大的 $y$，二倍尺度比 $U(2y)/U(y)$ 介于 $2^{\rho-\varepsilon}$ 与 $2^{\rho+\varepsilon}$ 之间。当 $x\ge x_0$ 时，各二倍尺度均在适用范围内。相乘 $k$ 次得 $2^{k(\rho-\varepsilon)}\le U(2^kx)/U(x)\le2^{k(\rho+\varepsilon)}$（$k=0$ 亦成立）。若 $2^k\le t<2^{k+1}$，上界由非减性和 $2^{k+1}\le2t$ 得 $2^{\rho+\varepsilon}t^{\rho+\varepsilon}$。下界若 $\rho-\varepsilon\ge0$，用 $2^k>t/2$ 得 $2^{-(\rho-\varepsilon)}t^{\rho-\varepsilon}$；若 $\rho-\varepsilon<0$，直接用 $U(tx)/U(x)\ge1\ge t^{\rho-\varepsilon}$。所以可统一令 $C=2^{\rho+\varepsilon}$，得到式（48.2）。对 $t\le1$，从起点 $tx$ 乘比例 $1/t$，对式（48.2）取倒数即得式（48.3）。

例如固定起点 $x_0$，式（48.2）给出 $U(x)$ 关于常数倍的 $x^{\rho-\varepsilon}$ 与 $x^{\rho+\varepsilon}$ 之间的估计。所以 $\log U(x)/\log x\to\rho$。这个结论比式（48.1）弱：前者仅确定对数增长阶，不能推出各固定尺度比的收敛性。

## 48.3　Karamata 积分公式

**定理 48.3（单调情形的 Karamata 积分公式）。** 设 $U:[1,\infty)\to\mathbb R$ 局部可积、最终正且非减，正则变动指数为 $\rho$。对固定实数 $\alpha$，若 $\alpha+\rho>-1$，则
$$
 \int_1^x s^\alpha U(s)\,ds
          \sim\frac{x^{\alpha+1}U(x)}{\alpha+\rho+1}.
 \tag{48.4}
$$
若 $\alpha+\rho<-1$，则
$$
 \int_x^\infty s^\alpha U(s)\,ds
          \sim\frac{x^{\alpha+1}U(x)}{-\alpha-\rho-1}.
 \tag{48.5}
$$
这里 $f\sim g$ 表示比值趋于一。

**证明。** 在式（48.4）中作变量替换 $s=xt$，除以 $x^{\alpha+1}U(x)$。在固定区间 $0<t\le1$ 上，将 $t^\alpha U(xt)/U(x)$ 在 $xt<x_0$ 时定义为零。由正则变动性，该带指标的积分核逐点趋于 $t^{\alpha+\rho}$，在 $0<t\le1$ 由式（48.3）用 $Ct^{\alpha+\rho-\varepsilon}$ 支配。选取充分小的 $\varepsilon>0$，使该指数仍大于 $-1$。$1\le s\le x_0$ 的部分是固定的有限积分，除以 $x^{\alpha+1}U(x)$ 后消失：以固定的 $x_0\ge1$ 为基点应用式（48.2），得 $x^{\alpha+1}U(x)\ge c x^{\alpha+\rho+1-\varepsilon}$，其中 $c>0$ 与 $x$ 无关，而指数严格为正，故分母趋于无穷。于是由支配收敛，极限为 $\int_0^1t^{\alpha+\rho}dt$，得到式（48.4）。

对尾积分同样采用变量替换 $s=xt$，此时 $t\ge1$。当 $x\ge x_0$ 时，用式（48.2）的上界 $Ct^{\alpha+\rho+\varepsilon}$，选取 $\varepsilon>0$ 使指数小于 $-1$，故尾积分有限且此上界可积。再用支配收敛，得到极限 $\int_1^\infty t^{\alpha+\rho}dt$，得到式（48.5）。边界 $\alpha+\rho=-1$ 不在结论中，因为在该临界情形仅由正则变动指数不足以判定积分的收敛性。

## 习题

<div data-mb-exercise="ch48-ex01">

**习题 48.1（幂次与对数因子的正则变动）。** 对 $U(x)=x^\rho(\log x)^\beta$（充分大的 $x$，$\rho>0$，$\beta\in\mathbb R$），证明它最终非减且正则变动，计算其指数。$\beta$ 改变时，哪个结论不变，哪个渐近因子仍然不同？

</div>

<div data-mb-exercise="ch48-ex02">

**习题 48.2（对数增长阶不足以推出正则变动）。** 令 $U(x)=x(2+\sin(\log x))$，$x>0$。证明它严格递增且 $\log U(x)/\log x\to1$，但不是正则变动函数。可选 $t=e^\pi$ 和两条使 $\sin(\log x)=\pm1$ 的数列。

</div>

<div data-mb-exercise="ch48-ex03">

**习题 48.3（纯幂函数的积分）。** 用 $U(s)=s^\rho$ 在积分定义域内直接计算式（48.4）或式（48.5）的积分，检验公式的常数，并说明 $\alpha+\rho=-1$ 时出现什么。

</div>

<div data-mb-exercise="ch48-ex04">

**习题 48.4（对数因子的积分渐近式）。** 用定理 48.3 分别求 $\int_e^x t(\log t)^{-2}\,dt$ 与 $\int_x^\infty t^{-2}(\log t)^{-2}\,dt$ 的渐近等价式。将它们写成同一个 $U$ 配两种不同权重的积分。

</div>

<div data-mb-exercise="ch48-ex05">

**习题 48.5（临界指数的尾积分）。** 对 $U_1(t)=t$ 与 $U_2(t)=t(\log t)^{-2}$（$t$ 充分大），两者都是指数为 $1$ 的最终非减函数。取权重 $t^{-2}$，比较各自的无穷远积分。为何指数已经确定，仍不能把式（48.5）延伸到这个边界？

</div>

[本章习题解答](SOLUTIONS.md#第四十八章)
