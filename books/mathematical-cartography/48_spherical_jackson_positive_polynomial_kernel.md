# 第四十八章　更尖锐的球面正多项式核：从平方根尺度到反次数尺度

第四十七章利用非负轴对称多项式核，使球面连续函数得到一致多项式逼近。其中简单幂核对 Lipschitz 函数的误差阶为次数的负二分之一次幂。我们可以保留非负性、精确归一化与有限次数，同时改用由三角多项式平方构造的更紧集中的核。本章给出完整的定量估计，说明逼近误差怎样改进到次数的负一次幂。

## 48.1　一个从有限几何级数得到的球面多项式

记 $S^2=\{x\in\mathbb R^3:|x|=1\}$，使用归一化球面面积测度 $\sigma$，总量为一。两点的球面角距离为 $\theta=\arccos(x\cdot y)\in[0,\pi]$，弦距为 $|x-y|=2\sin(\theta/2)\le\theta$。对于整数 $m\ge2$，定义
$$
 q_m(\theta)=\left|\sum_{j=0}^{m-1}e^{ij\theta}\right|^4
             =\left(\frac{\sin(m\theta/2)}{\sin(\theta/2)}\right)^4,
 \tag{48.1}
$$
在 $\theta=0$ 处连续取值 $m^4$。它非负且只依赖两点的夹角。由有限和的模平方展开，
$$
 \left|\sum_{j=0}^{m-1}e^{ij\theta}\right|^2
      =m+2\sum_{k=1}^{m-1}(m-k)\cos(k\theta).
 \tag{48.2}
$$
而 $\cos(k\theta)=T_k(\cos\theta)$，其中 Chebyshev 多项式递推 $T_0=1,T_1(s)=s,T_{k+1}(s)=2sT_k(s)-T_{k-1}(s)$ 直接由余弦加法公式得到，次数恰为 $k$。所以 $q_m$ 是关于 $s=\cos\theta=x\cdot y$ 的次数至多 $2(m-1)$ 的多项式。

定义归一化常数与核
$$
 Z_m=\frac12\int_0^\pi q_m(\theta)\sin\theta\,d\theta,\qquad
 K_m(x,y)=\frac{q_m(\arccos(x\cdot y))}{Z_m}.
 \tag{48.3}
$$
球面极坐标给对固定 $x$ 的径向积分公式，故 $K_m(x,\cdot)\,d\sigma$ 是概率测度；对换 $x,y$，同样有 $\int K_m(x,y)\,d\sigma(x)=1$。归一化常数严格正，因为 $q_m$ 在零角附近正。该核是常见 Jackson 型正核的一种简单球面版本。

## 48.2　归一化量级与尾概率

关键是角距离尺度 $1/m$，而非 $1/\sqrt m$。

**引理 48.1（球面核的集中量级）。** 对所有 $m\ge2$，
$$
 \frac{8}{\pi^5}m^2\le Z_m
 \le\frac{1+\pi^4}{4}m^2.
 \tag{48.4}
$$
且对 $0<\delta\le\pi$，
$$
 \int_{\theta(x,y)>\delta}K_m(x,y)\,d\sigma(y)
 \le\frac{\pi^9}{32m^2\delta^2}.
 \tag{48.5}
$$

**证明。** 一方面有限和的模不超过 $m$；另一方面在 $0<\theta\le\pi$ 有 $\sin(\theta/2)\ge\theta/\pi$、分子绝对值至多一，故
$$
 q_m(\theta)\le\min(m^4,\pi^4\theta^{-4}).
 \tag{48.6}
$$
在 $0\le\theta\le1/m$，则有 $m\theta/2\le1/2$、$\sin(m\theta/2)\ge m\theta/\pi$，且 $\sin(\theta/2)\le\theta/2$。因此 $q_m(\theta)\ge(2m/\pi)^4$。又在这一区间 $\sin\theta\ge2\theta/\pi$，代入归一化积分给
$$
 Z_m\ge\frac12(2m/\pi)^4\frac2\pi\int_0^{1/m}\theta\,d\theta
       =\frac8{\pi^5}m^2.
$$
上界使用 $\sin\theta\le\theta$ 与 (48.6)，拆分于 $1/m$，
$$
 Z_m\le\frac12m^4\int_0^{1/m}\theta\,d\theta
        +\frac{\pi^4}2\int_{1/m}^\pi\theta^{-3}\,d\theta
 \le\frac{1+\pi^4}4m^2 .
$$
对尾积分从 $\delta$ 起，直接用 (48.6) 的第二项，归一化后
$$
 \frac1{2Z_m}\int_\delta^\pi q_m(\theta)\sin\theta\,d\theta
 \le\frac{\pi^4}{2Z_m}\int_\delta^\infty\theta^{-3}\,d\theta
 \le\frac{\pi^9}{32m^2\delta^2}.
$$
证毕。

尾概率的右边在很小的 $\delta$ 时可能大于一，当然还可与一取最小值。这里并未断言跨过 $1/m$ 尺度以后核恒为零；它仍有正的平滑尾部。

## 48.3　小于二阶的集中矩

**定理 48.2（角距离矩）。** 对任意 $0<\beta<2$，令
$$
 C_\beta=\frac{\pi^5}{16}
 \left(\frac1{\beta+2}+\frac{\pi^4}{2-\beta}\right).
$$
则对每个 $x\in S^2$，
$$
 \int_{S^2}\theta(x,y)^\beta K_m(x,y)\,d\sigma(y)
       \le C_\beta m^{-\beta}.
 \tag{48.7}
$$

**证明。** 同样用极坐标、$\sin\theta\le\theta$ 及 (48.6)，未归一化的矩至多
$$
 \begin{aligned}
 \frac12m^4\int_0^{1/m}\theta^{\beta+1}\,d\theta
 +\frac{\pi^4}{2}\int_{1/m}^\pi\theta^{\beta-3}\,d\theta
 &\le\frac{m^{2-\beta}}{2(\beta+2)}
       +\frac{\pi^4m^{2-\beta}}{2(2-\beta)} .
 \end{aligned}
$$
再除以 $Z_m\ge8m^2/\pi^5$，即得到 (48.7)。证毕。

特别在 $\beta=1$ 时，期望角距离为 $O(m^{-1})$，期望弦距因弦距不超过角距离同样被控制。若要求二阶矩，这个积分拆分在第二项出现 $\int_{1/m}^\pi\theta^{-1}d\theta=\log(\pi m)$；同一方法得到 $O(m^{-2}\log(m+1))$ 上界，而不能直接取 $\beta=2$ 代入 $C_\beta$。边界阶数的对数来自本核的尾衰减估计，不应忽略。

## 48.4　对球面函数的 Jackson 型逼近

定义线性算子
$$
 (\mathcal J_m f)(x)=\int_{S^2}K_m(x,y)f(y)\,d\sigma(y).
 \tag{48.8}
$$
由于核是 $x\cdot y$ 的次数至多 $2(m-1)$ 的多项式，展开后把每个关于 $x$ 的单项式系数用关于 $y$ 的积分求出，$\mathcal J_m f$ 就是该次数上界的三变量多项式在球面上的限制。核非负且积分为一，使算子在一致范数下为压缩映射，且保持常数函数。

**定理 48.3（Hölder 逼近速率）。** 若 $f$ 满足以弦距为准的 Hölder 条件 $|f(x)-f(y)|\le L|x-y|^\beta$，其中 $0<\beta\le1$，则
$$
 \|\mathcal J_m f-f\|_\infty
 \le L C_\beta m^{-\beta}.
 \tag{48.9}
$$
对任何次数上界 $t\ge2$，选择 $m=1+\lfloor t/2\rfloor$，即可在次数至多 $t$ 的多项式空间内得到 $O(t^{-\beta})$ 的一致逼近上界。

**证明。** 用概率归一性将差写成核积分
$$
 |\mathcal J_m f(x)-f(x)|
 \le\int K_m(x,y)|f(y)-f(x)|\,d\sigma(y)
 \le L\int K_m(x,y)\theta(x,y)^\beta\,d\sigma(y).
$$
由 (48.7) 得 (48.9)。选定的 $m$ 使次数 $2(m-1)\le t$，且 $m\ge t/2$，因此得到后半结论。证毕。

一般连续函数同样有一致收敛：给定 $\varepsilon>0$，紧球面上的一致连续性选取 $\delta>0$ 使角距离不超过 $\delta$ 时函数值差小于 $\varepsilon$；其余积分至多 $2\|f\|_\infty$ 乘 (48.5) 的尾界，随 $m$ 增长趋零。这里较好的速率来自显式正核，而不是对最佳多项式逼近的黑箱调用。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 直接展开 (48.2) 的模平方，说明 $\cos(k\theta)$ 的系数为 $2(m-k)$。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 当 $m=2$ 时用 $s=\cos\theta$ 写出 $q_2$，计算 $Z_2$ 及归一化核。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 用 (48.6) 和 (48.4) 证明二阶角距离矩满足 $O(m^{-2}\log(m+1))$ 上界，写出一个明确的常数表达式。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 若 $f$ 关于球面弧距是 $L$-Lipschitz 函数，利用 (48.7) 证明次数至多 $t$ 的一致逼近误差不超过 $2LC_1/t$（$t\ge2$）。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 若 $f$ 连续且 $f\ge0$，为什么 $\mathcal J_m f\ge0$？若 $f$ 为常数，说明逼近误差恰为零，而非只有大 $m$ 时趋零。

</div>
